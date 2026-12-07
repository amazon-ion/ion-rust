use crate::ion_data::{IonDataHash, IonDataOrd, IonEq};
use crate::result::IonFailure;
use crate::{IonResult, SymbolRef};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt::{Debug, Display, Formatter};
use std::hash::{Hash, Hasher};
use std::mem::ManuallyDrop;
use std::num::NonZeroUsize;
use std::sync::Arc;

#[cfg(not(any(target_pointer_width = "32", target_pointer_width = "64")))]
compile_error!("the tagged `SymbolText` representation supports only 32-bit and 64-bit targets");

/// The size of a `SymbolText`: three words.
const SYMBOL_TEXT_SIZE: usize = 3 * size_of::<usize>();

/// Maximum number of UTF-8 bytes that a `SymbolText` stores inline.
///
/// On a 64-bit target this is 15, the capacity that a 16-byte `SymbolText` (two words, one of
/// which ends in the tag byte) would have. Inline text therefore uses only the first two of the
/// three words, and reducing `SymbolText` to 16 bytes would not reduce the inline capacity. On a
/// 32-bit target it is 11: all three words except the tag byte.
const INLINE_STR_CAP: usize = if SYMBOL_TEXT_SIZE - 1 < 15 {
    SYMBOL_TEXT_SIZE - 1
} else {
    15
};

/// The tag is the most significant byte of the little-endian `tag_word`, which is the last byte of
/// a `SymbolText` in memory.
const TAG_SHIFT: u32 = usize::BITS - 8;

// `SymbolText` is embedded in every `Symbol`, and therefore in every `Value` and `Element`.
// Growing it past three words would inflate all three.
const _: () = assert!(
    size_of::<SymbolText>() == SYMBOL_TEXT_SIZE,
    "SymbolText must be three words"
);
// Every tag is nonzero, so `tag_word` is never zero, and zero is a niche.
const _: () = assert!(
    size_of::<Option<Symbol>>() == SYMBOL_TEXT_SIZE,
    "Option<Symbol> must use the tag_word niche"
);
// The `unsafe` code in `SymbolText::inline` and `SymbolText::text` depends on these bounds.
const _: () = assert!(INLINE_STR_CAP <= 16, "load_words reads at most 16 bytes");
const _: () = assert!(
    INLINE_STR_CAP < SYMBOL_TEXT_SIZE,
    "inline text must end before the tag byte"
);
const _: () = assert!(
    INLINE_STR_CAP <= INLINE_LEN_MASK as usize,
    "the inline length must fit in the tag's length bits"
);

/// Tag values. `UNKNOWN_TAG`, `OWNED`, `STATIC`, and `SHARED` say how the text is stored. Inline
/// text has the `INLINE` bit set, and the low five bits are its length. No tag is zero.
const UNKNOWN_TAG: u8 = 0x10;
const OWNED: u8 = 0x01;
const STATIC: u8 = 0x02;
const SHARED: u8 = 0x04;
const INLINE: u8 = 0x80;
const INLINE_LEN_MASK: u8 = 0x1F;

/// How a `SymbolText` stores its text.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub(crate) enum TextKind {
    /// `$0`.
    Unknown,
    /// A `Box<str>` that this `SymbolText` owns.
    Owned,
    /// A `&'static str`.
    Static,
    /// An `Arc<str>` that this `SymbolText` holds a reference count of.
    Shared,
    /// Up to [`INLINE_STR_CAP`] bytes stored in the `SymbolText`.
    Inline,
}

/// Stores or points to the text of a given [Symbol], in three words.
///
/// `tag_word` holds a little-endian `usize` whose most significant byte, the last byte of the
/// `SymbolText` in memory, is the tag. Constructors write whole words, and `eq` compares the three
/// fields. Inline text is read as bytes through `bytes()`. The text of every other value is read
/// through `ptr` and `len`.
/// * Unknown: `ptr` is null, `len` is zero, and `tag_word` is only the tag.
/// * Owned, Static, Shared: `ptr` points to the text, `len` is its length (little-endian), and
///   `tag_word` is only the tag. The text is a `Box<str>` from `Box::into_raw`, a `&'static str`,
///   or an `Arc<str>` from `Arc::into_raw`.
/// * Inline: the length is the low five bits of the tag, not `len`. The first that many bytes in
///   memory are the text, and the bytes after it, up to the tag, are zero. The `ptr` and `len`
///   fields (and on 32-bit targets, the low bytes of `tag_word`) hold text bytes.
///
/// `#[repr(C)]` fixes the field order `ptr`, `len`, `tag_word`, which `inline` and `bytes()` rely
/// on to place text in the first bytes and the tag in the last byte.
#[repr(C)]
pub(crate) struct SymbolText {
    ptr: *const u8,
    len: usize,
    tag_word: NonZeroUsize,
}

// SAFETY: A `SymbolText` owns a `Box<str>`, holds a reference count of an `Arc<str>`, refers to a
// `&'static str`, or (for inline and unknown text) holds only plain bytes. Each of those is `Send`
// and `Sync`. Through `&SymbolText`, the only operations are reads of the fields and of the text,
// and `clone`'s increment of an `Arc` count, which is atomic.
unsafe impl Send for SymbolText {}
// SAFETY: See `Send` above.
unsafe impl Sync for SymbolText {}

impl SymbolText {
    // SAFETY: `UNKNOWN_TAG` with a null `ptr` and a zero `len`.
    pub(crate) const UNKNOWN: Self =
        unsafe { Self::from_raw_parts(std::ptr::null(), 0, UNKNOWN_TAG) };

    /// Builds a `SymbolText` from its fields. Panics if `tag` is zero.
    ///
    /// # Safety
    ///
    /// `tag` must be `UNKNOWN_TAG`, `OWNED`, `STATIC`, or `SHARED`, and `ptr` and `len` must match
    /// it:
    /// * `UNKNOWN_TAG`: `ptr` is null and `len` is zero.
    /// * `OWNED`: `ptr` and `len` come from `Box::into_raw` of a `Box<str>`, and the result takes
    ///   ownership of that box.
    /// * `STATIC`: `ptr` and `len` are those of a `&'static str`.
    /// * `SHARED`: `ptr` and `len` come from `Arc::into_raw` of an `Arc<str>`, and the result takes
    ///   over the strong count that the `Arc` held.
    const unsafe fn from_raw_parts(ptr: *const u8, len: usize, tag: u8) -> Self {
        let Some(tag_word) = NonZeroUsize::new(((tag as usize) << TAG_SHIFT).to_le()) else {
            panic!("tags are nonzero");
        };
        Self {
            ptr,
            len: len.to_le(),
            tag_word,
        }
    }

    pub(crate) fn owned(text: Box<str>) -> Self {
        let len = text.len();
        // SAFETY: `OWNED` with the pointer and length from `Box::into_raw`. The result owns the
        // box.
        unsafe { Self::from_raw_parts(Box::into_raw(text) as *const u8, len, OWNED) }
    }

    pub(crate) const fn static_text(text: &'static str) -> Self {
        // SAFETY: `STATIC` with the pointer and length of a `&'static str`.
        unsafe { Self::from_raw_parts(text.as_ptr(), text.len(), STATIC) }
    }

    pub(crate) fn shared(text: Arc<str>) -> Self {
        let len = text.len();
        // SAFETY: `SHARED` with the pointer and length from `Arc::into_raw`. The result holds the
        // count that `text` held.
        unsafe { Self::from_raw_parts(Arc::into_raw(text) as *const u8, len, SHARED) }
    }

    /// Copies `text` into an inline `SymbolText`. Returns `None` if `text` is longer than
    /// [`INLINE_STR_CAP`] bytes.
    #[inline]
    pub(crate) fn inline(text: &str) -> Option<Self> {
        let bytes = text.as_bytes();
        let len = bytes.len();
        if len > INLINE_STR_CAP {
            return None;
        }
        let mut words = text_words(bytes);
        words[2] |= usize::from(INLINE | len as u8) << TAG_SHIFT;
        // SAFETY: `[usize; 3]` and `SymbolText` are both `SYMBOL_TEXT_SIZE` bytes. Little-endian
        // order puts `text` in the first `len` bytes, zeros after it, and the tag in the last
        // byte. The early return keeps `len <= INLINE_STR_CAP`, and the `INLINE_STR_CAP`
        // assertions keep that within the 16 bytes that `load_words` reads and before the tag
        // byte. The tag is `INLINE | len`, which is nonzero, so the third word is a valid
        // `NonZeroUsize`. `ptr` holds text bytes instead of an address. The `transmute` docs state
        // that integers convert to pointers and back without loss, so `bytes()` reads those text
        // bytes back unchanged. `ptr` is never dereferenced, because the tag is not a pointer kind.
        Some(unsafe { std::mem::transmute::<[usize; 3], Self>(words.map(usize::to_le)) })
    }

    #[inline]
    fn tag_bits(&self) -> u8 {
        (usize::from_le(self.tag_word.get()) >> TAG_SHIFT) as u8
    }

    pub(crate) fn kind(&self) -> TextKind {
        match self.tag_bits() {
            tag if tag & INLINE != 0 => TextKind::Inline,
            UNKNOWN_TAG => TextKind::Unknown,
            OWNED => TextKind::Owned,
            STATIC => TextKind::Static,
            SHARED => TextKind::Shared,
            tag => unreachable!("invalid SymbolText tag {tag:#04x}"),
        }
    }

    /// The bytes of `self`, in memory order. Call this only on inline values: for a pointer
    /// variant, the first word is a pointer, and its bytes are not to be read as integers.
    #[inline]
    fn bytes(&self) -> &[u8; SYMBOL_TEXT_SIZE] {
        debug_assert!(
            self.tag_bits() & INLINE != 0,
            "bytes() of a non-inline value"
        );
        // SAFETY: `SymbolText` is `SYMBOL_TEXT_SIZE` bytes with no padding, so every byte is
        // initialized, and a `u8` array has alignment 1. The reference has the lifetime of `&self`.
        // On an inline value, `ptr` holds an integer with no provenance (see `inline`), so its
        // bytes are plain text bytes.
        unsafe { &*(self as *const Self).cast::<[u8; SYMBOL_TEXT_SIZE]>() }
    }

    /// The text of a pointer variant, as a raw pointer.
    #[inline]
    fn str_ptr(&self) -> *const str {
        let len = usize::from_le(self.len);
        std::ptr::slice_from_raw_parts(self.ptr, len) as *const str
    }

    #[inline]
    pub(crate) fn text(&self) -> Option<&str> {
        let tag = self.tag_bits();
        if tag & INLINE != 0 {
            let len = usize::from(tag & INLINE_LEN_MASK);
            debug_assert!(len <= INLINE_STR_CAP, "inline length {len}");
            // SAFETY: An inline `SymbolText` comes only from `inline`, which stores all of a
            // `&str` of `len <= INLINE_STR_CAP` bytes at the front of `bytes`. The
            // `INLINE_STR_CAP <= INLINE_LEN_MASK` assertion keeps that length within the tag's
            // length bits, so `len` here is the stored length. The
            // `INLINE_STR_CAP < SYMBOL_TEXT_SIZE` assertion keeps `..len` in bounds.
            return Some(unsafe {
                std::str::from_utf8_unchecked(self.bytes().get_unchecked(..len))
            });
        }
        if tag == UNKNOWN_TAG {
            return None;
        }
        debug_assert!(
            matches!(tag, OWNED | STATIC | SHARED),
            "invalid SymbolText tag {tag:#04x}"
        );
        // SAFETY: A pointer variant's `ptr` and `len` come from a `Box<str>`, `&'static str`, or
        // `Arc<str>` that lives at least as long as `self`.
        Some(unsafe { &*self.str_ptr() })
    }

    /// Returns the text as a `String`, without copying an owned `Box<str>`. Returns `None` for
    /// unknown text.
    pub(crate) fn into_string(self) -> Option<String> {
        if self.tag_bits() == OWNED {
            let this = ManuallyDrop::new(self);
            // SAFETY: `ptr` and `len` come from `Box::into_raw` in `owned`. `ManuallyDrop` keeps
            // `Drop` from freeing the box a second time.
            let text = unsafe { Box::from_raw(this.str_ptr() as *mut str) };
            return Some(text.into_string());
        }
        self.text().map(String::from)
    }

    /// A copy of the bits of `self`.
    ///
    /// # Safety
    ///
    /// `self` must not be `OWNED`: the copy and `self` would both free the same `Box<str>`. If
    /// `self` is `SHARED`, the caller must already have incremented the `Arc` strong count for
    /// the copy.
    #[inline]
    unsafe fn copy_bits(&self) -> Self {
        Self {
            ptr: self.ptr,
            len: self.len,
            tag_word: self.tag_word,
        }
    }
}

impl Drop for SymbolText {
    #[inline]
    fn drop(&mut self) {
        match self.tag_bits() {
            // SAFETY: `ptr` and `len` come from `Box::into_raw` in `owned`, and only `drop` and
            // `into_string` release them.
            OWNED => drop(unsafe { Box::from_raw(self.str_ptr() as *mut str) }),
            // SAFETY: `ptr` and `len` come from `Arc::into_raw` in `shared` or a `clone` that
            // incremented the count, and `self` holds one count.
            SHARED => drop(unsafe { Arc::from_raw(self.str_ptr()) }),
            // `UNKNOWN_TAG`, `STATIC`, and inline tags: nothing to release.
            _ => {}
        }
    }
}

impl Clone for SymbolText {
    #[inline]
    fn clone(&self) -> Self {
        match self.tag_bits() {
            OWNED => {
                // SAFETY: `self` owns the `Box<str>` that `ptr` and `len` came from, so it is live.
                let text: &str = unsafe { &*self.str_ptr() };
                Self::owned(Box::from(text))
            }
            SHARED => {
                // SAFETY: `self` holds a count of the `Arc<str>` that `ptr` and `len` came from,
                // so it is live. The copy holds the new count, so `copy_bits` may copy a `SHARED`
                // value.
                unsafe {
                    Arc::increment_strong_count(self.str_ptr());
                    self.copy_bits()
                }
            }
            // `UNKNOWN_TAG`, `STATIC`, and inline tags: the bits are the whole value.
            // SAFETY: `self` is neither `OWNED` nor `SHARED`.
            _ => unsafe { self.copy_bits() },
        }
    }
}

impl Debug for SymbolText {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        let name = match self.kind() {
            TextKind::Unknown => return f.write_str("Unknown"),
            TextKind::Owned => "Owned",
            TextKind::Static => "Static",
            TextKind::Shared => "Shared",
            TextKind::Inline => "Inline",
        };
        f.debug_tuple(name)
            .field(&self.text().unwrap_or_default())
            .finish()
    }
}

impl Hash for SymbolText {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let text = self.text().unwrap_or("");
        text.hash(state)
    }
}

impl PartialEq<Self> for SymbolText {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        // Identical fields mean identical text: inline text is zero-filled up to a tag that holds
        // its length, and a pointer variant's fields are its tag, address, and length. Equal text
        // can still have different fields (different storage kinds or allocations), so otherwise
        // compare the text. The field compares use `&`, not `&&`, so that in a release build for
        // aarch64 they compile to one branch instead of three.
        ((self.ptr == other.ptr) & (self.len == other.len) & (self.tag_word == other.tag_word))
            || self.text() == other.text()
    }
}

impl Eq for SymbolText {}

impl PartialOrd<Self> for SymbolText {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SymbolText {
    fn cmp(&self, other: &Self) -> Ordering {
        // `None` (unknown text, `$0`) is less than known text.
        self.text().cmp(&other.text())
    }
}

/// Reads `bytes`, which is at most 16 bytes, as two little-endian `u64`s, with zeros after the end
/// of `bytes`. Every load has a fixed width and stays within `bytes`: each length range loads the
/// first and last bytes of `bytes`, which overlap when `bytes` is shorter than twice the load
/// width.
///
/// Copying `bytes` into a zeroed byte buffer with `copy_from_slice` instead compiles (in a release
/// build for aarch64) to a `memcpy` call of variable length through a stack buffer; these loads
/// compile to register loads and shifts with no call.
#[inline]
fn load_words(bytes: &[u8]) -> (u64, u64) {
    let len = bytes.len();
    debug_assert!(len <= 16, "load_words reads at most 16 bytes, got {len}");
    if len >= 8 {
        // The last 8 bytes, shifted down past the bytes that `low` holds. At `len == 8`, all of
        // them are in `low`.
        let last = load::<8>(bytes, len - 8);
        let high = last.checked_shr(8 * (16 - len) as u32).unwrap_or(0);
        (load::<8>(bytes, 0), high)
    } else if len >= 4 {
        let last = load::<4>(bytes, len - 4) << (8 * (len - 4));
        (load::<4>(bytes, 0) | last, 0)
    } else if len >= 2 {
        let last = load::<2>(bytes, len - 2) << (8 * (len - 2));
        (load::<2>(bytes, 0) | last, 0)
    } else if len == 1 {
        (u64::from(bytes[0]), 0)
    } else {
        (0, 0)
    }
}

/// Reads `bytes`, which is at most [`INLINE_STR_CAP`] bytes, as three words whose little-endian
/// bytes are the text followed by zeros. The most significant byte of the third word, where the tag
/// goes, is zero; the caller adds the tag and stores each word with `to_le`. The text fits in the
/// first two words.
#[cfg(target_pointer_width = "64")]
#[inline]
fn text_words(bytes: &[u8]) -> [usize; 3] {
    let (low, high) = load_words(bytes);
    [low as usize, high as usize, 0]
}

/// Reads `bytes`, which is at most [`INLINE_STR_CAP`] bytes, as three words whose little-endian
/// bytes are the text followed by zeros. The most significant byte of the third word, where the tag
/// goes, is zero; the caller adds the tag and stores each word with `to_le`.
#[cfg(target_pointer_width = "32")]
#[inline]
fn text_words(bytes: &[u8]) -> [usize; 3] {
    let (low, high) = load_words(bytes);
    [low as usize, (low >> 32) as usize, high as usize]
}

/// Reads the `N` bytes of `bytes` at `start` as a little-endian integer.
#[inline]
fn load<const N: usize>(bytes: &[u8], start: usize) -> u64 {
    let mut word = [0u8; 8];
    word[..N].copy_from_slice(&bytes[start..start + N]);
    u64::from_le_bytes(word)
}

/// The text of a fully resolved field name, annotation, or symbol value. If the symbol has known
/// text (that is: the symbol is not `$0`), the `Symbol` either holds the text itself (short text
/// may be stored inline, without a heap allocation) or refers to text stored elsewhere, such as in
/// a symbol table or a `'static` string.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Clone)]
pub struct Symbol {
    pub(crate) text: SymbolText,
}

impl Symbol {
    /// Returns a `Symbol` that owns `text`. Short text is stored inline, and the `String` is
    /// dropped. Longer text is kept on the heap; any unused capacity in the `String` is released,
    /// which may reallocate.
    ///
    /// `text` is converted to a `String` before its length is checked. For borrowed text,
    /// `Symbol::from(&str)` does not allocate when the text is short.
    pub fn owned<I: Into<String>>(text: I) -> Symbol {
        let text = text.into();
        let text = match SymbolText::inline(&text) {
            Some(inline) => inline,
            None => SymbolText::owned(text.into_boxed_str()),
        };
        Symbol { text }
    }

    /// Returns a `Symbol` that shares `text` with other holders of the same `Arc<str>`.
    ///
    /// Use this only if you already have an `Arc<str>`. Otherwise, prefer
    /// [`Symbol::shared_text`].
    pub fn shared(text: Arc<str>) -> Symbol {
        Symbol {
            text: SymbolText::shared(text),
        }
    }

    /// Returns a `Symbol` holding a copy of `text` that can be cloned without allocating. Short
    /// text is stored inline. Longer text is copied into an `Arc<str>` that clones share.
    pub fn shared_text(text: &str) -> Symbol {
        let text = match SymbolText::inline(text) {
            Some(inline) => inline,
            None => SymbolText::shared(Arc::from(text)),
        };
        Symbol { text }
    }

    pub const fn static_text(text: &'static str) -> Symbol {
        Symbol {
            text: SymbolText::static_text(text),
        }
    }

    pub fn unknown_text() -> Symbol {
        Symbol {
            text: SymbolText::UNKNOWN,
        }
    }

    pub fn text(&self) -> Option<&str> {
        self.text.text()
    }

    pub fn expect_text(&self) -> IonResult<&str> {
        match self.text() {
            Some(text) => Ok(text),
            None => IonResult::decoding_error("symbol has unknown text"),
        }
    }
}

impl IonEq for Symbol {
    fn ion_eq(&self, other: &Self) -> bool {
        self == other
    }
}

impl IonDataOrd for Symbol {
    fn ion_cmp(&self, other: &Self) -> Ordering {
        self.cmp(other)
    }
}

impl IonDataHash for Symbol {
    fn ion_data_hash<H: Hasher>(&self, state: &mut H) {
        self.hash(state)
    }
}

// We cannot use a blanket impl for AsRef<str> as that would prevent us from
// optimizing the From<String> case, a conversion which can be performed
// without cloning.

impl From<&str> for Symbol {
    fn from(text: &str) -> Self {
        let text = match SymbolText::inline(text) {
            Some(inline) => inline,
            None => SymbolText::owned(Box::from(text)),
        };
        Symbol { text }
    }
}

impl From<String> for Symbol {
    fn from(text: String) -> Self {
        Symbol::owned(text)
    }
}

impl From<&String> for Symbol {
    fn from(text: &String) -> Self {
        text.as_str().into()
    }
}

/// Short text is copied inline. Longer text shares the `Arc`'s allocation.
impl From<&Arc<str>> for Symbol {
    fn from(text: &Arc<str>) -> Self {
        let text = match SymbolText::inline(text) {
            Some(inline) => inline,
            None => SymbolText::shared(Arc::clone(text)),
        };
        Symbol { text }
    }
}

impl<'a> From<&'a Symbol> for Symbol {
    fn from(text: &'a Symbol) -> Self {
        text.clone()
    }
}

impl<'a> From<SymbolRef<'a>> for Symbol {
    fn from(symbol_ref: SymbolRef<'a>) -> Self {
        symbol_ref.to_owned()
    }
}

impl Display for Symbol {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self.text() {
            None => write!(f, "$0"),
            Some(text) => write!(f, "'{text}'"),
        }
    }
}

impl<A: AsRef<str>> PartialEq<A> for Symbol {
    fn eq(&self, other: &A) -> bool {
        self.text()
            // If the symbol has known text, compare it to the provide text
            .map(|t| t == other.as_ref())
            // If there's no text, it's definitely not equivalent to the provided text
            .unwrap_or(false)
    }
}

impl PartialEq<Symbol> for String {
    fn eq(&self, other: &Symbol) -> bool {
        other.text().map(|t| t == self.as_str()).unwrap_or(false)
    }
}

impl PartialEq<Symbol> for &str {
    fn eq(&self, other: &Symbol) -> bool {
        other.text().map(|t| &t == self).unwrap_or(false)
    }
}

// Note that if the Symbol has no text, this will return the empty string. This is unfortunate,
// but implementing this trait is necessary to allow `Symbol` to be used as a HashMap key.
// See issue https://github.com/amazon-ion/ion-rust/issues/444 for more information.
impl Borrow<str> for Symbol {
    fn borrow(&self) -> &str {
        // If the
        self.text().unwrap_or("")
    }
}

#[cfg(test)]
mod symbol_tests {
    use super::*;
    use rstest::rstest;

    /// This is a test to ensure that the static_text function is const.
    const TEST_STATIC_TEXT_IS_CONST: Symbol = Symbol::static_text("foo");

    #[test]
    fn test_static_text_is_const() {
        // Uses the above `const` to prevent it from being considered dead code.
        assert_eq!(TEST_STATIC_TEXT_IS_CONST, "foo")
    }

    #[test]
    fn ordering_and_eq() {
        let mut symbols = vec![
            Symbol::owned("foo"),
            Symbol::shared(Arc::from("bar")),
            Symbol::shared(Arc::from("baz")),
            owned_variant("quux"),
        ];
        // Sort the list to demonstrate that our Ord implementation works.
        symbols.as_mut_slice().sort();
        // Equality testing doesn't depend on what kind of Symbol it is, just the text.
        // We can compare the sorted version of the vec above to this one and it will
        // be considered equal.
        let expected = vec![
            Symbol::owned("bar"),
            Symbol::owned("baz"),
            Symbol::owned("foo"),
            Symbol::owned("quux"),
        ];
        assert_eq!(symbols, expected)
    }

    #[test]
    fn partial_eq_str() {
        let symbols = vec![
            Symbol::shared(Arc::from("bar")),
            Symbol::shared(Arc::from("baz")),
            Symbol::owned("foo"),
            owned_variant("quux"),
        ];
        // Equality testing for a rust str with symbol
        let expected = vec!["bar", "baz", "foo", "quux"];
        assert_eq!(symbols, expected)
    }

    /// A `Symbol` stored as `Owned`, regardless of the text's length.
    fn owned_variant(text: &str) -> Symbol {
        Symbol {
            text: SymbolText::owned(Box::from(text)),
        }
    }

    /// `len` bytes of ASCII text.
    fn ascii(len: usize) -> String {
        "a".repeat(len)
    }

    /// Exactly `INLINE_STR_CAP` bytes, mostly 3-byte chars.
    fn multibyte_at_cap() -> String {
        "日".repeat(INLINE_STR_CAP / 3) + &ascii(INLINE_STR_CAP % 3)
    }

    /// A 3-byte char that starts at the last inline byte, so the inline limit falls inside it.
    fn multibyte_across_cap() -> String {
        ascii(INLINE_STR_CAP - 1) + "日"
    }

    /// Each way of building a `Symbol` that owns a copy of the text.
    type OwnedTextConstructor = fn(&str) -> Symbol;
    const FROM_STR: OwnedTextConstructor = |text| Symbol::from(text);
    const FROM_STRING: OwnedTextConstructor = |text| Symbol::from(text.to_owned());
    const FROM_STRING_REF: OwnedTextConstructor = |text| Symbol::from(&text.to_owned());
    const OWNED_STR: OwnedTextConstructor = |text| Symbol::owned(text);
    const OWNED_STRING: OwnedTextConstructor = |text| Symbol::owned(text.to_owned());
    const SYMBOL_REF_TO_OWNED: OwnedTextConstructor = |text| SymbolRef::with_text(text).to_owned();

    #[rstest]
    fn owned_text_up_to_cap_is_inline(
        #[values(
            ascii(0),
            ascii(1),
            ascii(INLINE_STR_CAP - 1),
            ascii(INLINE_STR_CAP),
            multibyte_at_cap()
        )]
        text: String,
        #[values(
            FROM_STR,
            FROM_STRING,
            FROM_STRING_REF,
            OWNED_STR,
            OWNED_STRING,
            SYMBOL_REF_TO_OWNED
        )]
        constructor: OwnedTextConstructor,
    ) {
        assert!(text.len() <= INLINE_STR_CAP, "{} bytes", text.len());
        let symbol = constructor(&text);
        assert!(
            symbol.text.kind() == TextKind::Inline,
            "expected an Inline symbol for {text:?}, got {symbol:?}"
        );
        assert_eq!(symbol.text(), Some(text.as_str()));
    }

    #[rstest]
    fn owned_text_over_cap_is_owned(
        #[values(
            ascii(INLINE_STR_CAP + 1),
            multibyte_across_cap(),
            "日".repeat(INLINE_STR_CAP / 3 + 1)
        )]
        text: String,
        #[values(
            FROM_STR,
            FROM_STRING,
            FROM_STRING_REF,
            OWNED_STR,
            OWNED_STRING,
            SYMBOL_REF_TO_OWNED
        )]
        constructor: OwnedTextConstructor,
    ) {
        assert!(text.len() > INLINE_STR_CAP, "{} bytes", text.len());
        let symbol = constructor(&text);
        assert!(
            symbol.text.kind() == TextKind::Owned,
            "expected an Owned symbol for {text:?}, got {symbol:?}"
        );
        assert_eq!(symbol.text(), Some(text.as_str()));
    }

    #[rstest]
    #[case::empty(ascii(0), true)]
    #[case::exactly_cap(ascii(INLINE_STR_CAP), true)]
    #[case::just_over_cap(ascii(INLINE_STR_CAP + 1), false)]
    fn shared_text_is_inline_up_to_cap(#[case] text: String, #[case] inline: bool) {
        let text = text.as_str();
        let symbol = Symbol::shared_text(text);
        assert_eq!(symbol.text(), Some(text));
        if inline {
            assert!(
                symbol.text.kind() == TextKind::Inline,
                "expected an Inline symbol for {text:?}, got {symbol:?}"
            );
        } else {
            assert!(
                symbol.text.kind() == TextKind::Shared,
                "expected a Shared symbol for {text:?}, got {symbol:?}"
            );
        }
    }

    #[rstest]
    #[case::empty(ascii(0), true)]
    #[case::exactly_cap(ascii(INLINE_STR_CAP), true)]
    #[case::multibyte_at_cap(multibyte_at_cap(), true)]
    #[case::just_over_cap(ascii(INLINE_STR_CAP + 1), false)]
    #[case::multibyte_across_cap(multibyte_across_cap(), false)]
    fn from_arc_str_is_inline_up_to_cap(#[case] text: String, #[case] inline: bool) {
        let arc: Arc<str> = Arc::from(text.as_str());
        let symbol = Symbol::from(&arc);
        assert_eq!(symbol.text(), Some(text.as_str()));
        match symbol.text.kind() {
            TextKind::Inline if inline => assert_eq!(Arc::strong_count(&arc), 1),
            TextKind::Shared if !inline => {
                assert_eq!(symbol.text().map(str::as_ptr), Some(arc.as_ptr()));
                assert_eq!(Arc::strong_count(&arc), 2);
            }
            _ => panic!("expected inline = {inline} for {text:?}, got {symbol:?}"),
        }
        drop(symbol);
        assert_eq!(
            Arc::strong_count(&arc),
            1,
            "dropping the symbol releases its count"
        );
    }

    /// Every length up to the cap round-trips inline, the bytes between the text and the tag are
    /// zero, which equality depends on, and the tag's low five bits are the length.
    #[test]
    fn inline_holds_text_of_every_length() {
        for len in 0..=INLINE_STR_CAP {
            let text: String = (b'a'..=b'z').cycle().take(len).map(char::from).collect();
            let Some(inline) = SymbolText::inline(&text) else {
                panic!("{len} bytes should fit inline");
            };
            let bytes = inline.bytes();
            assert_eq!(inline.kind(), TextKind::Inline);
            assert_eq!(inline.text(), Some(text.as_str()));
            assert!(
                bytes[len..SYMBOL_TEXT_SIZE - 1].iter().all(|&b| b == 0),
                "{bytes:?}"
            );
            assert_eq!(
                usize::from(bytes[SYMBOL_TEXT_SIZE - 1] & INLINE_LEN_MASK),
                len,
                "{bytes:?}"
            );
        }
        assert!(SymbolText::inline(&ascii(INLINE_STR_CAP + 1)).is_none());
    }

    /// Each kind of `SymbolText` clones to equal text and converts to a `String`.
    #[rstest]
    #[case::unknown(SymbolText::UNKNOWN, TextKind::Unknown, None)]
    #[case::inline(SymbolText::inline("foo").unwrap(), TextKind::Inline, Some("foo"))]
    #[case::owned(SymbolText::owned(Box::from("foo")), TextKind::Owned, Some("foo"))]
    #[case::static_text(SymbolText::static_text("foo"), TextKind::Static, Some("foo"))]
    #[case::shared(SymbolText::shared(Arc::from("foo")), TextKind::Shared, Some("foo"))]
    fn each_kind_clones_and_converts(
        #[case] text: SymbolText,
        #[case] kind: TextKind,
        #[case] expected: Option<&str>,
    ) {
        assert_eq!(text.kind(), kind);
        assert_eq!(text.text(), expected);
        let clone = text.clone();
        assert_eq!(clone.kind(), kind);
        assert_eq!(clone, text);
        assert_eq!(clone.into_string().as_deref(), expected);
        assert_eq!(text.into_string().as_deref(), expected);
    }

    fn hash_of(symbol: &Symbol) -> u64 {
        use std::collections::hash_map::DefaultHasher;
        let mut hasher = DefaultHasher::new();
        symbol.hash(&mut hasher);
        hasher.finish()
    }

    /// A `Symbol`'s identity is its text, not its storage variant.
    #[rstest]
    #[case::owned(owned_variant("name"))]
    #[case::shared(Symbol::shared(Arc::from("name")))]
    #[case::static_text(Symbol::static_text("name"))]
    fn inline_matches_other_variants(#[case] other: Symbol) {
        let symbol = Symbol::from("name");
        assert!(symbol.text.kind() == TextKind::Inline, "{symbol:?}");
        assert_eq!(symbol, other);
        assert_eq!(other, symbol);
        assert_eq!(symbol.cmp(&other), Ordering::Equal);
        assert_eq!(hash_of(&symbol), hash_of(&other));
    }

    #[test]
    fn shared_text_clones_share_text() {
        let symbol = Symbol::shared_text(&ascii(INLINE_STR_CAP + 1));
        let clone = symbol.clone();
        assert_eq!(symbol.text.kind(), TextKind::Shared, "{symbol:?}");
        assert_eq!(clone.text.kind(), TextKind::Shared, "{clone:?}");
        assert_eq!(
            symbol.text().map(str::as_ptr),
            clone.text().map(str::as_ptr),
            "clone does not share text"
        );
    }

    #[test]
    fn shared_clone_and_drop_update_the_strong_count() {
        let arc: Arc<str> = Arc::from("foo");
        let symbol = Symbol::shared(Arc::clone(&arc));
        assert_eq!(Arc::strong_count(&arc), 2);
        let clone = symbol.clone();
        assert_eq!(Arc::strong_count(&arc), 3);
        drop(clone);
        assert_eq!(Arc::strong_count(&arc), 2);
        drop(symbol);
        assert_eq!(Arc::strong_count(&arc), 1);
    }

    #[test]
    fn inline_cap_depends_on_pointer_width() {
        let expected = if cfg!(target_pointer_width = "64") {
            15
        } else {
            11
        };
        assert_eq!(INLINE_STR_CAP, expected);
    }

    #[rstest]
    #[case::unknown(Symbol::unknown_text(), "Symbol { text: Unknown }")]
    #[case::inline(Symbol::from("foo"), r#"Symbol { text: Inline("foo") }"#)]
    #[case::owned(owned_variant("foo"), r#"Symbol { text: Owned("foo") }"#)]
    #[case::static_text(Symbol::static_text("foo"), r#"Symbol { text: Static("foo") }"#)]
    #[case::shared(Symbol::shared(Arc::from("foo")), r#"Symbol { text: Shared("foo") }"#)]
    fn debug_format(#[case] symbol: Symbol, #[case] expected: &str) {
        assert_eq!(format!("{symbol:?}"), expected);
    }

    /// Text that two `static_text` symbols share, so that they have the same `ptr`.
    static FOO: &str = "foo";

    /// Symbols with different text are unequal, including pairs whose text bytes match up to the
    /// shorter length.
    ///
    /// The fast path in `eq` compares `ptr`, `len`, and `tag_word`. `trailing_nul` differs only in
    /// `tag_word`, `different_inline` only in `ptr`, and `static_same_ptr` only in `len`.
    /// `last_inline_byte` differs only in `tag_word` on a 32-bit target and only in `len` on a
    /// 64-bit target.
    #[rstest]
    #[case::trailing_nul(Symbol::from("a"), Symbol::from("a\0"))]
    #[case::empty_and_unknown(Symbol::from(""), Symbol::unknown_text())]
    #[case::different_inline(Symbol::from("foo"), Symbol::from("bar"))]
    #[case::cap_and_prefix(
        Symbol::from(ascii(INLINE_STR_CAP)),
        Symbol::from(ascii(INLINE_STR_CAP - 1))
    )]
    #[case::last_inline_byte(
        Symbol::from(ascii(INLINE_STR_CAP)),
        Symbol::from(ascii(INLINE_STR_CAP - 1) + "b")
    )]
    #[case::static_same_ptr(Symbol::static_text(FOO), Symbol::static_text(&FOO[..2]))]
    #[case::owned_and_shared(owned_variant("foo"), Symbol::shared(Arc::from("bar")))]
    fn different_text_is_unequal(#[case] a: Symbol, #[case] b: Symbol) {
        assert_ne!(a, b);
        assert_ne!(b, a);
        assert_ne!(a.cmp(&b), Ordering::Equal);
    }
}
