use crate::ion_data::{IonDataHash, IonDataOrd, IonEq};
use crate::result::IonFailure;
use crate::{IonResult, SymbolRef};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt::{Debug, Display, Formatter};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

/// Maximum number of UTF-8 bytes an [`InlineStr`] can store inline.
///
/// An `InlineStr` is `INLINE_STR_CAP + 1` bytes. With the one-byte tag of `SymbolText`, the
/// `Inline` variant fills three words: 22 bytes of text on 64-bit targets and 10 on 32-bit
/// targets. Every other variant is at most two words.
const INLINE_STR_CAP: usize = 3 * size_of::<usize>() - 2;

// `SymbolText` is embedded in every `Symbol`, and therefore in every `Value` and `Element`.
// Growing it past three words would inflate all three.
const _: () = assert!(
    size_of::<SymbolText>() == 3 * size_of::<usize>(),
    "SymbolText must be three words"
);

// `InlineStr::new` stores the length as a `u8`. `InlineStr::as_str`'s soundness depends on that
// conversion being lossless.
const _: () = assert!(INLINE_STR_CAP <= u8::MAX as usize, "len is stored as a u8");

/// An inline UTF-8 string of up to [`INLINE_STR_CAP`] bytes. Cloning it is a byte copy, with no
/// heap allocation or atomic reference count.
///
/// `PartialEq`/`Eq` are byte-wise; `new` zero-fills the unused tail of `buf`, so byte equality is
/// text equality.
#[derive(Copy, Clone, PartialEq, Eq)]
pub(crate) struct InlineStr {
    // Invariant: `len <= INLINE_STR_CAP` and `buf[..len]` is valid UTF-8. `new` is the only
    // constructor.
    len: u8,
    buf: [u8; INLINE_STR_CAP],
}

impl InlineStr {
    /// Copies `text` into an `InlineStr`. Returns `None` if `text` is longer than
    /// [`INLINE_STR_CAP`] bytes.
    #[inline]
    fn new(text: &str) -> Option<Self> {
        let bytes = text.as_bytes();
        if bytes.len() > INLINE_STR_CAP {
            return None;
        }
        let mut buf = [0u8; INLINE_STR_CAP];
        buf[..bytes.len()].copy_from_slice(bytes);
        Some(Self {
            len: bytes.len() as u8,
            buf,
        })
    }

    #[inline]
    pub(crate) fn as_str(&self) -> &str {
        // SAFETY: `new` is the only code that constructs an `InlineStr`. It returns `None` for text
        // over `INLINE_STR_CAP` bytes, so `self.len <= INLINE_STR_CAP == buf.len()` and the
        // unchecked slice is in bounds. Storing the length as a `u8` is lossless because of the
        // `INLINE_STR_CAP <= u8::MAX` assertion. `new` copies all of a `&str` into `buf`, so
        // `buf[..self.len]` is exactly the bytes of that `&str` and is valid UTF-8.
        unsafe { std::str::from_utf8_unchecked(self.buf.get_unchecked(..usize::from(self.len))) }
    }
}

impl Debug for InlineStr {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        Debug::fmt(self.as_str(), f)
    }
}

/// Stores or points to the text of a given [Symbol].
#[derive(Debug, Eq)]
pub(crate) enum SymbolText {
    // This Symbol shares its text with other holders of the same `Arc<str>`, such as a symbol table
    Shared(Arc<str>),
    // This Symbol owns its own text
    Owned(Box<str>),
    // This Symbol stores its text (at most `INLINE_STR_CAP` bytes) inline
    Inline(InlineStr),
    // This symbol has text that is statically defined (e.g. system symbol table text)
    Static(&'static str),
    // This Symbol is equivalent to SID zero (`$0`)
    Unknown,
}

impl SymbolText {
    fn text(&self) -> Option<&str> {
        let text = match self {
            SymbolText::Shared(s) => s.as_ref(),
            SymbolText::Owned(s) => s,
            SymbolText::Inline(s) => s.as_str(),
            SymbolText::Static(s) => s,
            SymbolText::Unknown => return None,
        };
        Some(text)
    }
}

impl Hash for SymbolText {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let text = self.text().unwrap_or("");
        text.hash(state)
    }
}

impl Clone for SymbolText {
    fn clone(&self) -> Self {
        match self {
            SymbolText::Owned(text) => SymbolText::Owned(text.clone()),
            SymbolText::Inline(text) => SymbolText::Inline(*text),
            SymbolText::Shared(text) => SymbolText::Shared(Arc::clone(text)),
            SymbolText::Static(text) => SymbolText::Static(text),
            SymbolText::Unknown => SymbolText::Unknown,
        }
    }
}

impl PartialEq<Self> for SymbolText {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl PartialOrd<Self> for SymbolText {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SymbolText {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.text(), other.text()) {
            // If both Symbols have known text, delegate the comparison to their text.
            (Some(s1), Some(s2)) => s1.cmp(s2),
            // Otherwise, $0 (unknown text) is treated as 'less than' known text
            (Some(_), None) => Ordering::Greater,
            (None, Some(_)) => Ordering::Less,
            (None, None) => Ordering::Equal,
        }
    }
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
        let text = match InlineStr::new(&text) {
            Some(inline) => SymbolText::Inline(inline),
            None => SymbolText::Owned(text.into_boxed_str()),
        };
        Symbol { text }
    }

    /// Returns a `Symbol` that shares `text` with other holders of the same `Arc<str>`.
    ///
    /// Use this only if you already have an `Arc<str>`. Otherwise, prefer
    /// [`Symbol::shared_text`].
    pub fn shared(text: Arc<str>) -> Symbol {
        Symbol {
            text: SymbolText::Shared(text),
        }
    }

    /// Returns a `Symbol` holding a copy of `text` that can be cloned without allocating. Short
    /// text is stored inline. Longer text is copied into an `Arc<str>` that clones share.
    pub fn shared_text(text: &str) -> Symbol {
        let text = match InlineStr::new(text) {
            Some(inline) => SymbolText::Inline(inline),
            None => SymbolText::Shared(Arc::from(text)),
        };
        Symbol { text }
    }

    pub const fn static_text(text: &'static str) -> Symbol {
        Symbol {
            text: SymbolText::Static(text),
        }
    }

    pub fn unknown_text() -> Symbol {
        Symbol {
            text: SymbolText::Unknown,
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
        let text = match InlineStr::new(text) {
            Some(inline) => SymbolText::Inline(inline),
            None => SymbolText::Owned(Box::from(text)),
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
            text: SymbolText::Owned(Box::from(text)),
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
            matches!(symbol.text, SymbolText::Inline(_)),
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
            matches!(symbol.text, SymbolText::Owned(_)),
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
                matches!(symbol.text, SymbolText::Inline(_)),
                "expected an Inline symbol for {text:?}, got {symbol:?}"
            );
        } else {
            assert!(
                matches!(symbol.text, SymbolText::Shared(_)),
                "expected a Shared symbol for {text:?}, got {symbol:?}"
            );
        }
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
        assert!(matches!(symbol.text, SymbolText::Inline(_)), "{symbol:?}");
        assert_eq!(symbol, other);
        assert_eq!(other, symbol);
        assert_eq!(symbol.cmp(&other), Ordering::Equal);
        assert_eq!(hash_of(&symbol), hash_of(&other));
    }

    #[test]
    fn shared_text_clones_share_text() {
        let symbol = Symbol::shared_text(&ascii(INLINE_STR_CAP + 1));
        let clone = symbol.clone();
        match (&symbol.text, &clone.text) {
            (SymbolText::Shared(original), SymbolText::Shared(cloned)) => assert!(
                Arc::ptr_eq(original, cloned),
                "clone does not share text: {symbol:?}, {clone:?}"
            ),
            _ => panic!("expected two Shared symbols, got {symbol:?} and {clone:?}"),
        }
    }
}
