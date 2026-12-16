use std::fmt::{Debug, Formatter};
use std::hash::{BuildHasher, RandomState};
use std::num::NonZeroU32;

use crate::constants::v1_0;
use crate::lazy::any_encoding::IonVersion;
use crate::result::IonFailure;
use crate::types::SymbolAddress;
use crate::{IonError, IonResult, Symbol, SymbolId};

/// Immutable system symbol tables defined by each version of the Ion specification.

#[derive(Debug, Copy, Clone)]
pub struct SystemSymbolTable {
    symbols_by_address: &'static [&'static str],
    symbols_by_text: &'static phf::Map<&'static str, usize>,
}

impl SystemSymbolTable {
    /// Returns the number of symbols in this system table **including `$0`**.
    pub const fn len(&self) -> usize {
        self.symbols_by_address.len() + 1
    }

    pub fn address_for_text(&self, text: &str) -> Option<usize> {
        self.symbols_by_text.get(text).copied()
    }

    pub fn text_for_address(&self, address: SymbolAddress) -> Option<&'static str> {
        self.symbols_by_address.get(address - 1).copied()
    }

    pub fn symbol_for_address(&self, address: SymbolAddress) -> Option<Symbol> {
        self.text_for_address(address).map(Symbol::static_text)
    }
}

pub static SYSTEM_SYMBOLS_1_0: &SystemSymbolTable = &SystemSymbolTable {
    symbols_by_address: v1_0::SYSTEM_SYMBOLS,
    symbols_by_text: &v1_0::SYSTEM_SYMBOL_TEXT_TO_ID,
};

/// Stores the mapping from Symbol IDs to text.
// SymbolTable instances always have at least system symbols; they are never empty.
#[allow(clippy::len_without_is_empty)]
#[derive(Clone)]
pub struct SymbolTable {
    ion_version: IonVersion,
    symbols_by_id: Vec<Symbol>,
}

impl Default for SymbolTable {
    fn default() -> Self {
        Self::empty(IonVersion::v1_0)
    }
}

impl SymbolTable {
    // This count refers to the number of system symbols that are permanently prefixed to the user
    // table. The count includes SID `$0`.
    const NUM_PREFIX_SYSTEM_SYMBOLS_1_0: usize = 10;
    const INITIAL_SYMBOLS_CAPACITY: usize = 32; // TODO: Adjust this based ion_version?

    /// Constructs a new symbol table pre-populated with the system symbol prefix defined in the spec
    /// as well as any 'default' symbols that are guaranteed to be present at the outset of a stream.
    pub(crate) fn new(ion_version: IonVersion) -> SymbolTable {
        let mut symbol_table = SymbolTable {
            ion_version,
            symbols_by_id: Vec::with_capacity(Self::INITIAL_SYMBOLS_CAPACITY),
        };
        symbol_table.initialize_with_all_system_symbols();
        symbol_table
    }

    /// Constructs a new symbol table pre-populated with the system symbol prefix defined in the spec.
    pub(crate) fn empty(ion_version: IonVersion) -> SymbolTable {
        // Enough to hold the 1.0 system table and several user symbols.
        let mut symbol_table = SymbolTable {
            ion_version,
            symbols_by_id: Vec::with_capacity(Self::INITIAL_SYMBOLS_CAPACITY),
        };
        symbol_table.initialize_with_prefix_system_symbols();
        symbol_table
    }

    /// Adds the system symbols which are a permanent prefix to the table.
    pub(crate) fn initialize_with_prefix_system_symbols(&mut self) {
        match self.ion_version {
            IonVersion::v1_0 => self.initialize_with_all_system_symbols(),
        }
    }

    /// Adds **all** of the system symbols to the table, not just the permanent prefix symbols.
    pub(crate) fn initialize_with_all_system_symbols(&mut self) {
        self.add_placeholder(); // $0

        let system_symbols = match self.ion_version {
            IonVersion::v1_0 => v1_0::SYSTEM_SYMBOLS,
        };

        self.symbols_by_id
            .extend(system_symbols.iter().copied().map(Symbol::static_text));
    }

    /// Sets the symbol table to the 'default' state used at the beginning of any stream of the
    /// current version, retaining the storage it has grown.
    pub(crate) fn reset_to_default(&mut self) {
        self.symbols_by_id.clear();
        self.initialize_with_all_system_symbols()
    }

    /// Sets the symbol table's contents to the permanent prefix used by the current Ion version.
    /// In Ion 1.0, this is the system symbol table (`$0`-`$10`).
    pub(crate) fn reset_to_prefix_only(&mut self) {
        match self.ion_version {
            IonVersion::v1_0 => {
                // Remove all user symbols ($10+)
                self.symbols_by_id
                    .truncate(Self::NUM_PREFIX_SYSTEM_SYMBOLS_1_0);
            }
        };
    }

    pub(crate) fn reset_to_version(&mut self, new_version: IonVersion) {
        self.ion_version = new_version;
        self.reset_to_default();
    }

    pub(crate) fn add_symbol(&mut self, symbol: Symbol) -> SymbolId {
        let id = self.symbols_by_id.len();
        self.symbols_by_id.push(symbol);
        id
    }

    /// Assigns unknown text to the next available symbol ID. This is used when an Ion reader
    /// encounters null or non-string values in a stream's symbol table.
    pub(crate) fn add_placeholder(&mut self) -> SymbolId {
        let sid = self.symbols_by_id.len();
        self.symbols_by_id.push(Symbol::unknown_text());
        sid
    }

    /// If defined, returns the Symbol ID associated with the provided text. If the text appears
    /// more than once, returns the lowest ID, as the Ion spec requires.
    ///
    /// This is a linear scan; readers resolve symbols by ID, not by text.
    pub fn sid_for<A: AsRef<str>>(&self, text: A) -> Option<SymbolId> {
        let text = text.as_ref();
        self.symbols_by_id
            .iter()
            .enumerate()
            .find(|(_, symbol)| symbol.text() == Some(text))
            .map(|(sid, _)| sid)
    }

    /// If defined, returns the text associated with the provided Symbol ID.
    pub fn text_for(&self, sid: SymbolId) -> Option<&str> {
        self.symbols_by_id
            // If the SID is out of bounds, returns None
            .get(sid)?
            // If the text is unknown, returns None
            .text()
    }

    /// If defined, returns the Symbol associated with the provided Symbol ID.
    pub fn symbol_for(&self, sid: SymbolId) -> Option<&Symbol> {
        self.symbols_by_id.get(sid)
    }

    /// Returns true if the provided symbol ID maps to an entry in the symbol table (i.e. it is in
    /// the range of known symbols: 0 to max_id)
    ///
    /// Note that a symbol ID can be valid but map to unknown text. If a symbol table contains
    /// a null or non-string value, that entry in the table will be defined but not have text
    /// associated with it.
    ///
    /// This method allows users to distinguish between a SID with unknown text and a SID that is
    /// invalid.
    pub fn sid_is_valid(&self, sid: SymbolId) -> bool {
        sid < self.symbols_by_id.len()
    }

    /// Returns a slice of references to the symbol text stored in the table.
    ///
    /// The symbol table can contain symbols with unknown text; see the documentation for
    /// [Symbol] for more information.
    pub fn symbols(&self) -> &[Symbol] {
        &self.symbols_by_id
    }

    /// Returns the number of symbol addresses at the head of the symbol table that are
    /// guaranteed to be system symbols.
    /// In Ion 1.0, the complete system symbol table always appears at the beginning of the
    /// active symbol table.
    pub fn permanent_system_prefix_count(&self) -> usize {
        match self.ion_version {
            IonVersion::v1_0 => Self::NUM_PREFIX_SYSTEM_SYMBOLS_1_0,
        }
    }

    /// Returns a slice of the symbols that were defined by the application--those that follow the
    /// system symbols in the table.
    pub fn application_symbols(&self) -> &[Symbol] {
        let num_sys_symbols = self.permanent_system_prefix_count();
        &self.symbols()[num_sys_symbols..]
    }

    /// Returns the slice of symbols that were defined by the specification and which are
    /// permanently prefixed to the beginning of the active symbol table.
    ///
    /// To get the full system symbol table for this Ion version (which may or may not be prefixed),
    /// use [`IonVersion::system_symbol_table`].
    pub fn prefixed_system_symbols(&self) -> &[Symbol] {
        let num_sys_symbols = self.permanent_system_prefix_count();
        &self.symbols()[0..num_sys_symbols]
    }

    /// Returns the number of symbols defined in the table.
    pub fn len(&self) -> usize {
        self.symbols_by_id.len()
    }

    pub fn ion_version(&self) -> IonVersion {
        self.ion_version
    }
}

/// The keys of a [`WriterSymbolTable`]'s [`TextKey`] hash. They are drawn at random when the
/// table's index is first allocated, which keys the hash of text of every length per table. Symbol
/// IDs are assigned in insertion order, so the keys do not affect what a writer encodes.
#[derive(Clone, Copy)]
struct TextKeySeed {
    /// XORed into the first operand of the multiply that hashes text with words, and the initial
    /// value of the first of [`hash_long_text`]'s two states.
    first: u64,
    /// XORed into the second operand of the multiply that hashes text with words, and the initial
    /// value of `hash_long_text`'s second state.
    second: u64,
    /// XORed into the second operand of the multiply that mixes each of `hash_long_text`'s 16-byte
    /// chunks.
    third: u64,
}

impl TextKeySeed {
    /// The keys of a table whose index has not been allocated. An index with no slots finds no
    /// key, so no key made with these is compared.
    const PLACEHOLDER: Self = Self::from_random(0);

    fn random() -> Self {
        Self::from_random(RandomState::new().hash_one(0u64))
    }

    const fn from_random(random: u64) -> Self {
        // The constants are the digits of pi that `rustc-hash`'s `hash_bytes` uses as its initial
        // state and its chunk constant.
        Self {
            first: 0x243f_6a88_85a3_08d3 ^ random,
            second: 0x1319_8a2e_0370_7344 ^ random.rotate_left(32),
            third: 0xa409_3822_299f_31d0 ^ random.rotate_left(16),
        }
    }
}

/// The two halves of the 128-bit product of `x` and `y`, XORed. The full product is computed on
/// targets of every pointer width.
#[inline]
fn multiply_mix(x: u64, y: u64) -> u64 {
    let product = (x as u128).wrapping_mul(y as u128);
    product as u64 ^ (product >> 64) as u64
}

/// The hash of text longer than [`TextKey::MAX_WORDS_LEN`] bytes: the 16-byte chunk loop and final
/// mix of `rustc-hash`'s `hash_bytes`, with the initial state and the chunk constant taken from
/// `seed`.
#[inline]
fn hash_long_text(bytes: &[u8], seed: &TextKeySeed) -> u64 {
    let len = bytes.len();
    debug_assert!(len > TextKey::MAX_WORDS_LEN);
    let mut s0 = seed.first;
    let mut s1 = seed.second;
    // A chunk starts only where more than 16 bytes remain. The last 16 are mixed in after the loop.
    for chunk in bytes[..len - 1].chunks_exact(16) {
        let mixed = multiply_mix(
            s0 ^ read_u64_le(chunk, 0),
            seed.third ^ read_u64_le(chunk, 8),
        );
        s0 = s1;
        s1 = mixed;
    }
    s0 ^= read_u64_le(bytes, len - 16);
    s1 ^= read_u64_le(bytes, len - 8);
    multiply_mix(s0, s1) ^ len as u64
}

/// What the writer's lookup index knows about a text: its length, its hash and, for text of at most
/// [`TextKey::MAX_WORDS_LEN`] bytes, two words holding its first and last 8 bytes (overlapping
/// when the text is shorter than 16), its first and last 4, or its first, middle, and last bytes.
/// Those cover every byte, so two texts of the same length with the same words are equal.
#[derive(Clone, Copy)]
struct TextKey {
    len: usize,
    words: Option<(u64, u64)>,
    hash: u64,
}

impl TextKey {
    const MAX_WORDS_LEN: usize = 16;

    /// The words' hash is a single 64x64-bit multiply of the two words. Longer text is hashed with
    /// [`hash_long_text`].
    #[inline]
    fn new(text: &str, seed: &TextKeySeed) -> Self {
        let bytes = text.as_bytes();
        let len = bytes.len();
        let words = match len {
            0 => (0, 0),
            1..=3 => (
                bytes[0] as u64 | (bytes[len / 2] as u64) << 8 | (bytes[len - 1] as u64) << 16,
                0,
            ),
            4..=7 => (
                u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64,
                u32::from_le_bytes([
                    bytes[len - 4],
                    bytes[len - 3],
                    bytes[len - 2],
                    bytes[len - 1],
                ]) as u64,
            ),
            8..=Self::MAX_WORDS_LEN => (read_u64_le(bytes, 0), read_u64_le(bytes, len - 8)),
            _ => {
                return Self {
                    len,
                    words: None,
                    hash: hash_long_text(bytes, seed),
                };
            }
        };
        Self {
            len,
            words: Some(words),
            hash: multiply_mix(words.0 ^ seed.first, words.1 ^ seed.second ^ len as u64),
        }
    }

    /// The bits of the key a slot stores: 24 bits of the hash and a length byte, which is the
    /// length of text with words and `MAX_WORDS_LEN + 1` for any longer text. So text with words
    /// never has the tag of text of another length.
    #[inline]
    fn tag(&self) -> u32 {
        (self.hash as u32) << 8 | self.len.min(Self::MAX_WORDS_LEN + 1) as u32
    }
}

#[inline]
fn read_u64_le(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(word)
}

/// The writer's text lookup index: an open-addressed table that probes linearly from the slot the
/// hash's top bits select.
///
/// A writer's symbols are only ever added until the whole table is cleared, and this relies on it:
/// there are no removals (so no tombstones), every entry's hash and slot are kept in insertion order
/// so that growing never re-hashes text and clearing touches only occupied slots, and the
/// [`TextKey`] words of each SID's text are kept by SID so that a probe compares two words instead
/// of reading the text arena.
struct SymbolIndex {
    /// `tag << 32 | sid` (see [`TextKey::tag`]), or `0` for an empty slot: SID 0 has no text, so it
    /// is never indexed. Empty, or a power-of-two number of slots that is at least two, at most half
    /// of them occupied, so that every probe sequence reaches an empty slot.
    slots: Vec<u64>,
    /// The `TextKey` words of each SID's text, by SID, or `(0, 0)` for text too long to have words.
    /// Empty, or one element for each SID below `NUM_SYSTEM_SIDS + capacity()`. Only the words of
    /// SIDs in a slot are read; those of other SIDs are `(0, 0)` or left from before a `clear`.
    words: Vec<(u64, u64)>,
    /// Each entry's hash and slot, in insertion order. Only the hash's top 32 bits are kept: a slot
    /// index is the hash's top `64 - shift` bits, and `shift` is at least 32 for any table of up to
    /// 2^32 slots, the most a `u32` slot position can address.
    entries: Vec<(u32, u32)>,
    /// `64 - log2(slots.len())`, which shifts a hash down to a slot index.
    shift: u32,
}

impl SymbolIndex {
    /// The number of Ion 1.0 system SIDs, including `$0`, which come before the first user SID.
    /// `words` keeps room for them ahead of the user SIDs.
    const NUM_SYSTEM_SIDS: usize = v1_0::system_symbol_ids::ION_SHARED_SYMBOL_TABLE + 1;

    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            words: Vec::new(),
            entries: Vec::new(),
            shift: u64::BITS,
        }
    }

    /// The number of entries the index can hold without growing.
    fn capacity(&self) -> usize {
        self.slots.len() / 2
    }

    /// The largest number of entries that any of the index's allocations has room for, not
    /// counting the system SIDs that `words` keeps room for.
    fn retained_capacity(&self) -> usize {
        self.capacity()
            .max(self.entries.capacity())
            .max(self.words.capacity().saturating_sub(Self::NUM_SYSTEM_SIDS))
    }

    #[cfg(test)]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns the SID of the text that `key` describes. `long_text_eq` compares the text of a
    /// candidate SID when the text is too long for `key` to have words.
    ///
    /// When `key` has words, a slot whose tag matches holds text of the same length (see
    /// [`TextKey::tag`]), so equal words mean equal text.
    #[inline]
    fn find(
        &self,
        key: &TextKey,
        mut long_text_eq: impl FnMut(SymbolId) -> bool,
    ) -> Option<SymbolId> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let tag = key.tag();
        // Masked so that indexing needs no bounds check; the shift alone keeps it in range.
        let mut index = (key.hash >> self.shift) as usize & mask;
        loop {
            let slot = self.slots[index];
            if slot == 0 {
                return None;
            }
            if (slot >> 32) as u32 == tag {
                let sid = slot as u32 as SymbolId;
                let matches = match key.words {
                    Some(words) => self.words[sid] == words,
                    None => long_text_eq(sid),
                };
                if matches {
                    return Some(sid);
                }
            }
            index = (index + 1) & mask;
        }
    }

    /// Grows the index if needed so that it can hold `additional` more entries.
    #[inline]
    fn reserve(&mut self, additional: usize) {
        let needed = self.entries.len() + additional;
        if needed > self.capacity() {
            self.grow(needed);
        }
    }

    #[inline(never)]
    fn grow(&mut self, needed: usize) {
        let num_slots = (needed * 2).next_power_of_two();
        let old_slots = std::mem::replace(&mut self.slots, vec![0; num_slots]);
        self.shift = u64::BITS - num_slots.trailing_zeros();
        debug_assert!(self.shift >= 32);
        for (hash_high, position) in &mut self.entries {
            let hash = (*hash_high as u64) << 32;
            let index = Self::first_empty_slot(&self.slots, self.shift, hash);
            self.slots[index] = old_slots[*position as usize];
            *position = index as u32;
        }
        // Exact, so that neither outgrows what `retained_capacity` reports for the slots. A SID
        // that `insert` adds is at most `NUM_SYSTEM_SIDS` plus the number of entries before it,
        // which is less than `capacity`, so `words` has an element for it.
        let capacity = self.capacity();
        self.entries.reserve_exact(capacity - self.entries.len());
        let num_words = Self::NUM_SYSTEM_SIDS + capacity;
        self.words.reserve_exact(num_words - self.words.len());
        self.words.resize(num_words, (0, 0));
    }

    #[inline]
    fn first_empty_slot(slots: &[u64], shift: u32, hash: u64) -> usize {
        let mask = slots.len() - 1;
        // The shift alone keeps the index in range. The mask lets the compiler drop the bounds
        // check where it can prove `slots` is non-empty, as in `grow`.
        let mut index = (hash >> shift) as usize & mask;
        while slots[index] != 0 {
            index = (index + 1) & mask;
        }
        index
    }

    /// Adds `sid`, whose text `key` describes and is not already indexed.
    ///
    /// User SIDs are assigned densely and every one is indexed, so `sid` is at most
    /// `NUM_SYSTEM_SIDS` plus the number of entries before it, and `words` has an element for it
    /// once `reserve` makes room for one more entry.
    fn insert(&mut self, key: &TextKey, sid: u32) {
        self.reserve(1);
        debug_assert!(
            (sid as usize) < self.words.len(),
            "SID {sid} is past the dense user SIDs the index has room for"
        );
        self.words[sid as usize] = key.words.unwrap_or((0, 0));
        let index = Self::first_empty_slot(&self.slots, self.shift, key.hash);
        self.slots[index] = (key.tag() as u64) << 32 | sid as u64;
        // The 4 GiB text arena holds fewer than 2^30 distinct texts, so there are at most 2^31
        // slots.
        self.entries.push(((key.hash >> 32) as u32, index as u32));
    }

    /// Empties the index. `words` keeps its contents, which no slot refers to until `insert`
    /// overwrites them.
    fn clear(&mut self) {
        for &(_, position) in &self.entries {
            self.slots[position as usize] = 0;
        }
        self.entries.clear();
    }

    /// Releases the memory beyond what `capacity` entries need. The index must be empty.
    fn shrink_to(&mut self, capacity: usize) {
        debug_assert!(self.entries.is_empty());
        // At least two slots, so that `shift` is less than 64.
        let num_slots = (capacity * 2).next_power_of_two().max(2);
        if num_slots < self.slots.len() {
            self.slots = vec![0; num_slots];
            self.shift = u64::BITS - num_slots.trailing_zeros();
        }
        // The slots that are kept can hold more than `capacity` entries, and `insert` relies on
        // `words` covering all of them.
        let capacity = self.capacity();
        self.entries.shrink_to(capacity);
        let num_words = Self::NUM_SYSTEM_SIDS + capacity;
        self.words.truncate(num_words);
        self.words.shrink_to(num_words);
    }
}

/// Symbol text stored back to back in one `String`, addressed by symbol ID.
struct SymbolTexts {
    arena: String,
    /// Each symbol's `(start, end)` byte range in `arena`, or `None` if its text is unknown.
    ranges: Vec<Option<(u32, NonZeroU32)>>,
}

impl SymbolTexts {
    fn with_capacity(num_symbols: usize, num_text_bytes: usize) -> Self {
        Self {
            arena: String::with_capacity(num_text_bytes),
            ranges: Vec::with_capacity(num_symbols),
        }
    }

    fn len(&self) -> usize {
        self.ranges.len()
    }

    fn get(&self, sid: SymbolId) -> Option<&str> {
        let (start, end) = (*self.ranges.get(sid)?)?;
        Some(&self.arena[start as usize..end.get() as usize])
    }

    fn get_bytes(&self, sid: SymbolId) -> Option<&[u8]> {
        let (start, end) = (*self.ranges.get(sid)?)?;
        Some(&self.arena.as_bytes()[start as usize..end.get() as usize])
    }

    /// Appends `text` and returns its symbol ID, or returns an `Err` if the arena would exceed
    /// `u32::MAX` bytes or the symbol ID would not fit in a `u32`.
    fn insert(&mut self, text: &str) -> IonResult<u32> {
        let start = self.arena.len();
        // The system symbols are inserted first and have non-empty text, so `end` is never 0.
        let end = start
            .checked_add(text.len())
            .and_then(|end| u32::try_from(end).ok())
            .and_then(NonZeroU32::new)
            .ok_or_else(|| IonError::encoding_error("symbol table text exceeds 4 GiB"))?;
        let sid = u32::try_from(self.ranges.len())
            .map_err(|_| IonError::encoding_error("symbol table exceeds u32::MAX symbols"))?;
        self.arena.push_str(text);
        self.ranges.push(Some((start as u32, end)));
        Ok(sid)
    }

    /// Assigns unknown text to the next symbol ID and returns it.
    fn insert_unknown_text(&mut self) -> SymbolId {
        let sid = self.ranges.len();
        self.ranges.push(None);
        sid
    }

    /// Keeps the first `num_symbols` symbols and their text.
    fn truncate(&mut self, num_symbols: usize) {
        self.ranges.truncate(num_symbols);
        let text_len = self
            .ranges
            .iter()
            .rev()
            .find_map(|range| *range)
            .map_or(0, |(_, end)| end.get() as usize);
        self.arena.truncate(text_len);
    }
}

/// The symbol table a writer uses to assign symbol IDs to text.
// Like `SymbolTable`, this always contains the system symbols, so it is never empty.
#[allow(clippy::len_without_is_empty)]
pub struct WriterSymbolTable {
    ion_version: IonVersion,
    texts: SymbolTexts,
    /// The SIDs of the user symbols, and of the system symbols `get_or_add` has looked up since the
    /// index was allocated, found by their text. A system symbol is added with its own SID and is
    /// never pending, and text is never assigned a second SID, so each text maps to its lowest SID.
    ids_by_text: SymbolIndex,
    /// The keys of `ids_by_text`'s hash: [`TextKeySeed::PLACEHOLDER`] until the index is
    /// allocated, then keys drawn at random, which are kept for the table's lifetime.
    text_key_seed: TextKeySeed,
    num_pending: usize,
}

impl WriterSymbolTable {
    const INITIAL_USER_SYMBOL_CAPACITY: usize = 32;
    const INITIAL_TEXT_CAPACITY: usize = 256;

    pub(crate) fn new(ion_version: IonVersion) -> Self {
        let num_system_symbols = ion_version.system_symbol_table().len();
        let mut table = Self {
            ion_version,
            texts: SymbolTexts::with_capacity(
                num_system_symbols + Self::INITIAL_USER_SYMBOL_CAPACITY,
                Self::INITIAL_TEXT_CAPACITY,
            ),
            // Allocated by the first `get_or_add` of user text, so a writer that interns only
            // system text never allocates it.
            ids_by_text: SymbolIndex::new(),
            text_key_seed: TextKeySeed::PLACEHOLDER,
            num_pending: 0,
        };
        table.texts.insert_unknown_text(); // $0
        for text in ion_version.system_symbol_table().symbols_by_address {
            table
                .texts
                .insert(text)
                .expect("system symbol text fits in the arena");
        }
        table
    }

    fn num_system_symbols(&self) -> usize {
        self.ion_version.system_symbol_table().len()
    }

    /// Returns the SID of the system symbol with the text `text`, if there is one.
    ///
    /// The system symbols are matched here rather than indexed in `ids_by_text`, so that neither a
    /// new table nor one reset for reuse has to hash them. A literal `match` is used rather than
    /// [`SystemSymbolTable::address_for_text`] because it is cheaper on the common miss: it
    /// branches on the text's length and compares a few words, where the `phf` map hashes the
    /// text first. `system_symbols_are_found_by_text` checks it against the system symbol table.
    #[inline]
    fn system_sid_for(ion_version: IonVersion, text: &str) -> Option<SymbolId> {
        use v1_0::system_symbol_ids as sid;
        match ion_version {
            IonVersion::v1_0 => match text {
                "$ion" => Some(sid::ION),
                "$ion_1_0" => Some(sid::ION_1_0),
                "$ion_symbol_table" => Some(sid::ION_SYMBOL_TABLE),
                "name" => Some(sid::NAME),
                "version" => Some(sid::VERSION),
                "imports" => Some(sid::IMPORTS),
                "symbols" => Some(sid::SYMBOLS),
                "max_id" => Some(sid::MAX_ID),
                "$ion_shared_symbol_table" => Some(sid::ION_SHARED_SYMBOL_TABLE),
                _ => None,
            },
        }
    }

    /// Returns the SID for `text`, interning the text and assigning it a new SID if needed.
    ///
    /// The Ion spec requires the lowest SID when more than one maps to the same text. This table
    /// assigns at most one SID to any text: a new SID only to text that neither `ids_by_text` nor
    /// the system symbols hold. So the only matching SID is the lowest.
    #[inline]
    pub(crate) fn get_or_add(&mut self, text: impl AsRef<str>) -> IonResult<SymbolId> {
        let text = text.as_ref();
        // Text of at most `TextKey::MAX_WORDS_LEN` bytes always has `TextKey` words (see
        // `TextKey`), which cover every byte, so it is found by comparing them and needs no text
        // comparison. Keeping this common case short, with the hashing and comparison of longer
        // text out of line, measured faster.
        if text.len() <= TextKey::MAX_WORDS_LEN {
            let key = TextKey::new(text, &self.text_key_seed);
            debug_assert!(key.words.is_some());
            // Text this table already holds, including system text looked up before, is found
            // here. An index with no allocation holds nothing, so this needs no capacity test.
            if let Some(sid) = self.ids_by_text.find(&key, |_| false) {
                return Ok(sid);
            }
            return self.add(text, key);
        }
        self.get_or_add_long_text(text)
    }

    /// [`get_or_add`](Self::get_or_add) for text too long to have `TextKey` words.
    #[inline(never)]
    fn get_or_add_long_text(&mut self, text: &str) -> IonResult<SymbolId> {
        let key = TextKey::new(text, &self.text_key_seed);
        let texts = &self.texts;
        if let Some(sid) = self
            .ids_by_text
            .find(&key, |sid| texts.get_bytes(sid) == Some(text.as_bytes()))
        {
            return Ok(sid);
        }
        self.add(text, key)
    }

    /// Returns the SID of `text`, which `ids_by_text` does not hold, and indexes it: a system
    /// symbol's own SID, or a new SID for any other text.
    // Out of line so that `get_or_add`'s lookup, which almost always finds the text, does not
    // keep this path's state live across its probe.
    #[inline(never)]
    fn add(&mut self, text: &str, mut key: TextKey) -> IonResult<SymbolId> {
        let system_sid = Self::system_sid_for(self.ion_version, text);
        if self.ids_by_text.capacity() == 0 {
            // System text is resolved without allocating the index.
            if let Some(sid) = system_sid {
                return Ok(sid);
            }
            // `key` was made with the placeholder keys. The index never returns to having no
            // slots, so the keys are drawn once per table. Drawing them here rather than in `new`
            // means a writer that adds no user symbols, such as a text writer, never draws them.
            self.text_key_seed = TextKeySeed::random();
            key = TextKey::new(text, &self.text_key_seed);
            // Starts the index at its working size rather than growing it a doubling at a time.
            self.ids_by_text.reserve(Self::INITIAL_USER_SYMBOL_CAPACITY);
        }
        let sid = match system_sid {
            // Later lookups of this system text find its SID in the index. System SIDs are less
            // than 10.
            Some(sid) => sid as u32,
            None => {
                let sid = self.texts.insert(text)?;
                self.num_pending += 1;
                sid
            }
        };
        self.ids_by_text.insert(&key, sid);
        Ok(sid as SymbolId)
    }

    /// If defined, returns the lowest Symbol ID associated with the provided text, as the Ion spec
    /// requires. This table never assigns two SIDs to the same text, so there is only one match.
    pub fn sid_for(&self, text: impl AsRef<str>) -> Option<SymbolId> {
        let text = text.as_ref();
        self.ids_by_text
            .find(&TextKey::new(text, &self.text_key_seed), |sid| {
                self.texts.get_bytes(sid) == Some(text.as_bytes())
            })
            .or_else(|| Self::system_sid_for(self.ion_version, text))
    }

    /// If defined, returns the text associated with the provided Symbol ID.
    #[cfg_attr(not(feature = "experimental-reader-writer"), allow(dead_code))]
    pub fn text_for(&self, sid: SymbolId) -> Option<&str> {
        self.texts.get(sid)
    }

    /// Returns true if `sid` is in the range defined by this table.
    pub fn sid_is_valid(&self, sid: SymbolId) -> bool {
        sid < self.len()
    }

    /// Returns the number of symbol addresses defined by this table, including SID 0.
    pub fn len(&self) -> usize {
        self.texts.len()
    }

    #[cfg_attr(not(feature = "experimental-reader-writer"), allow(dead_code))]
    pub fn ion_version(&self) -> IonVersion {
        self.ion_version
    }

    pub(crate) fn num_pending(&self) -> usize {
        self.num_pending
    }

    pub(crate) fn reset_num_pending(&mut self) {
        self.num_pending = 0;
    }

    /// Returns the text of each pending symbol, or `None` if its text is unknown.
    pub(crate) fn pending_texts(&self) -> impl Iterator<Item = Option<&str>> {
        debug_assert!(self.num_pending <= self.len() - self.num_system_symbols());
        let first_pending = self.len() - self.num_pending;
        (first_pending..self.len()).map(|sid| self.texts.get(sid))
    }

    /// Clears all user symbols while retaining ordinary working capacity and the system symbols.
    /// Oversized entry storage and text storage are capped independently.
    pub(crate) fn reset_for_reuse(
        &mut self,
        max_retained_symbols: usize,
        max_retained_text_bytes: usize,
    ) {
        let num_system_symbols = self.num_system_symbols();
        self.texts.truncate(num_system_symbols);
        self.texts.arena.shrink_to(max_retained_text_bytes);
        self.texts.ranges.shrink_to(max_retained_symbols);
        self.num_pending = 0;

        // The index holds user symbols and looked-up system symbols, neither of which outlives the
        // document; system symbols are found again by `system_sid_for`.
        let oversized = self.ids_by_text.retained_capacity() > max_retained_symbols;
        self.ids_by_text.clear();
        if oversized {
            self.ids_by_text
                .shrink_to(Self::INITIAL_USER_SYMBOL_CAPACITY);
        }
    }

    /// An upper bound on the symbol entries this table retains: the larger of the SID storage's
    /// capacity (which counts the system symbols) and the text index's (which does not).
    #[cfg(test)]
    pub(crate) fn retained_capacity(&self) -> usize {
        self.texts
            .ranges
            .capacity()
            .max(self.ids_by_text.retained_capacity())
    }

    /// The number of symbol-text bytes this table can retain without reallocating.
    #[cfg(test)]
    pub(crate) fn retained_text_capacity(&self) -> usize {
        self.texts.arena.capacity()
    }
}

impl Debug for SymbolTable {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "SymbolTable {{")?;
        for (address, symbol) in self.symbols().iter().enumerate() {
            write!(f, "{}: {:?}, ", address, symbol.text())?;
        }
        write!(f, "}}")
    }
}

#[cfg(test)]
mod reader_symbol_table_tests {
    use super::*;

    #[test]
    fn sid_for_returns_the_lowest_matching_sid() {
        let mut table = SymbolTable::new(IonVersion::v1_0);
        table.add_symbol(Symbol::owned("foo"));
        table.add_symbol(Symbol::owned("name"));
        table.add_symbol(Symbol::owned("foo"));

        assert_eq!(table.sid_for("$ion"), Some(1));
        assert_eq!(table.sid_for("name"), Some(4));
        assert_eq!(table.sid_for("foo"), Some(10));
        assert_eq!(table.sid_for("bar"), None);
    }

    #[test]
    fn sid_for_empty_text_does_not_match_sid_zero() {
        let table = SymbolTable::new(IonVersion::v1_0);
        assert_eq!(table.sid_for(""), None);
    }

    #[test]
    fn sid_for_empty_text_matches_only_empty_symbols() {
        let mut table = SymbolTable::new(IonVersion::v1_0);
        table.add_symbol(Symbol::unknown_text());
        assert_eq!(table.sid_for(""), None);

        table.add_symbol(Symbol::owned(""));
        assert_eq!(table.sid_for(""), Some(11));

        table.add_symbol(Symbol::unknown_text());
        assert_eq!(table.sid_for(""), Some(11));
    }

    #[test]
    fn reset_to_prefix_only_removes_user_symbols() {
        let mut table = SymbolTable::new(IonVersion::v1_0);
        table.add_symbol(Symbol::owned("foo"));
        table.add_symbol(Symbol::owned("name"));

        table.reset_to_prefix_only();
        table.add_symbol(Symbol::owned("bar"));

        assert_eq!(table.len(), 11);
        assert_eq!(table.sid_for("foo"), None);
        assert_eq!(table.sid_for("name"), Some(4));
        assert_eq!(table.sid_for("bar"), Some(10));
        assert_eq!(table.text_for(10), Some("bar"));
    }
}

#[cfg(test)]
mod writer_symbol_table_tests {
    use super::*;
    use rstest::rstest;

    /// Text of every `TextKey` length class is found again, and text of the same length that
    /// differs in any one byte is not mistaken for it.
    #[rstest]
    fn lookups_distinguish_text_of_every_length(
        #[values(0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 15, 16, 17, 40)] len: usize,
    ) -> IonResult<()> {
        let text: String = (0..len).map(|i| (b'a' + i as u8 % 26) as char).collect();
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        // Allocates the index, so that the lookups below go through it.
        table.get_or_add("first")?;
        let sid = table.get_or_add(&text)?;
        assert_eq!(table.get_or_add(&text)?, sid);
        assert_eq!(table.sid_for(&text), Some(sid));
        for position in 0..len {
            let mut changed = text.clone();
            changed.replace_range(position..position + 1, "Z");
            assert_eq!(table.sid_for(&changed), None, "{changed:?}");
            assert_ne!(table.get_or_add(&changed)?, sid, "{changed:?}");
        }
        Ok(())
    }

    #[test]
    #[cfg_attr(miri, ignore = "too slow under Miri")]
    fn lookups_survive_index_growth() -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        let sids = (0..1000)
            .map(|i| table.get_or_add(format!("symbol{i}")))
            .collect::<IonResult<Vec<_>>>()?;
        for (i, sid) in sids.iter().enumerate() {
            assert_eq!(table.sid_for(format!("symbol{i}")), Some(*sid));
            assert_eq!(table.get_or_add(format!("symbol{i}"))?, *sid);
        }
        assert_eq!(table.sid_for("name"), Some(4));
        assert_eq!(table.sid_for("symbol1000"), None);
        Ok(())
    }

    /// Text of one repeated byte has the same `TextKey` words at every length in a size class, and
    /// each length is still a different symbol.
    #[rstest]
    fn runs_of_one_byte_are_distinct_at_every_length(
        #[values("a", "\0")] byte: &str,
    ) -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        let texts: Vec<String> = (0..=TextKey::MAX_WORDS_LEN + 1)
            .map(|len| byte.repeat(len))
            .collect();
        let sids = texts
            .iter()
            .map(|text| table.get_or_add(text))
            .collect::<IonResult<Vec<_>>>()?;
        let first_user_sid = table.num_system_symbols();
        assert_eq!(
            sids,
            (first_user_sid..first_user_sid + texts.len()).collect::<Vec<_>>()
        );
        for (text, sid) in texts.iter().zip(&sids) {
            assert_eq!(table.sid_for(text), Some(*sid), "{text:?}");
        }
        Ok(())
    }

    /// After a reset that follows growth, no slot is occupied, no old text is found, and new text
    /// gets SIDs from the first user SID again. With `shrink_first`, the index was grown, shrunk by
    /// a reset, and grown again before that.
    #[rstest]
    fn lookups_after_a_reset_that_follows_growth(
        #[values(false, true)] shrink_first: bool,
    ) -> IonResult<()> {
        const NUM_TEXTS: usize = 100;
        // Text without words when `i % 3 == 2`, and with words otherwise.
        fn text(round: usize, i: usize) -> String {
            if i % 3 == 2 {
                format!("round {round}, a symbol longer than sixteen bytes {i}")
            } else {
                format!("r{round}s{i}")
            }
        }
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        let first_user_sid = table.num_system_symbols();
        if shrink_first {
            for i in 0..NUM_TEXTS {
                table.get_or_add(text(0, i))?;
            }
            table.reset_for_reuse(64, usize::MAX);
            assert!(table.ids_by_text.capacity() <= 64);
        }
        for i in 0..NUM_TEXTS {
            assert_eq!(table.get_or_add(text(1, i))?, first_user_sid + i);
        }
        table.reset_for_reuse(usize::MAX, usize::MAX);
        assert!(table.ids_by_text.slots.iter().all(|&slot| slot == 0));
        for i in 0..NUM_TEXTS {
            assert_eq!(table.sid_for(text(1, i)), None, "{}", text(1, i));
        }
        // Other text, added in reverse order. A SID whose first-round text had words now has text
        // with other words or with none, and one whose text had none now has text with words. So
        // the `words` that the first round left for a SID never match its new text's, and a lookup
        // of text with words finds it only if `insert` replaced them.
        let reversed_sid = |i: usize| first_user_sid + NUM_TEXTS - 1 - i;
        for i in (0..NUM_TEXTS).rev() {
            assert_eq!(table.get_or_add(text(2, i))?, reversed_sid(i));
        }
        for i in 0..NUM_TEXTS {
            assert_eq!(table.sid_for(text(1, i)), None, "{}", text(1, i));
            assert_eq!(
                table.sid_for(text(2, i)),
                Some(reversed_sid(i)),
                "{}",
                text(2, i)
            );
        }
        Ok(())
    }

    /// Text with words that are all zero, like those stored for long text, is not found as a long
    /// text with the same hash, even when the two lengths are equal in their low 8 bits.
    #[rstest]
    #[case::empty("", 256)]
    #[case::one_nul("\0", 257)]
    #[case::four_nuls("\0\0\0\0", 260)]
    #[case::eight_nuls("\0\0\0\0\0\0\0\0", 264)]
    fn short_text_does_not_match_long_text_with_its_hash(
        #[case] text: &str,
        #[case] long_len: usize,
    ) {
        let short = TextKey::new(text, &TextKeySeed::random());
        let long = TextKey {
            len: long_len,
            words: None,
            hash: short.hash,
        };
        let mut index = SymbolIndex::new();
        index.insert(&long, 10);
        // Every long text compares equal here, so only the tag and the words tell the keys apart.
        assert_eq!(index.find(&short, |_| true), None);
        assert_eq!(index.find(&long, |_| true), Some(10));
    }

    /// Keys with the same hash and words whose lengths are in the same size class, as text of one
    /// repeated byte has, do not match: the tag holds the length.
    #[rstest]
    #[case::one_to_three_bytes(1, 3)]
    #[case::four_to_seven_bytes(4, 7)]
    #[case::eight_to_sixteen_bytes(8, 16)]
    fn short_keys_of_different_lengths_do_not_match(#[case] len: usize, #[case] other_len: usize) {
        let key = |len| TextKey {
            len,
            words: Some((1, 2)),
            hash: 0x1234_5678_9abc_def0,
        };
        let mut index = SymbolIndex::new();
        index.insert(&key(len), 10);
        assert_eq!(index.find(&key(other_len), |_| true), None);
        assert_eq!(index.find(&key(len), |_| true), Some(10));
    }

    /// Keys with the same hash and length share a tag and probe the same slots; each is still found
    /// by its words.
    #[test]
    fn keys_with_equal_tags_are_told_apart_by_their_words() {
        let hash = 0x1234_5678_9abc_def0;
        let first = TextKey {
            len: 5,
            words: Some((1, 2)),
            hash,
        };
        let second = TextKey {
            len: 5,
            words: Some((1, 3)),
            hash,
        };
        let mut index = SymbolIndex::new();
        index.insert(&first, 10);
        assert_eq!(index.find(&second, |_| true), None);
        index.insert(&second, 11);
        assert_eq!(index.find(&first, |_| true), Some(10));
        assert_eq!(index.find(&second, |_| true), Some(11));
    }

    /// Long-text keys with the same tag are told apart by `long_text_eq` alone.
    #[test]
    fn long_keys_with_equal_tags_are_told_apart_by_their_text() {
        let key = TextKey {
            len: 40,
            words: None,
            hash: 0x1234_5678_9abc_def0,
        };
        let mut index = SymbolIndex::new();
        index.insert(&key, 10);
        index.insert(&key, 11);
        assert_eq!(index.find(&key, |sid| sid == 11), Some(11));
        assert_eq!(index.find(&key, |sid| sid == 10), Some(10));
        assert_eq!(index.find(&key, |_| false), None);
    }

    /// A probe that reaches the last slot continues at the first, both when inserting and when
    /// growing re-places entries.
    #[test]
    fn probes_wrap_around_to_the_first_slot() {
        let keys: Vec<TextKey> = (0..3)
            .map(|i| TextKey {
                len: 5,
                words: Some((i, 0)),
                hash: u64::MAX,
            })
            .collect();
        let mut index = SymbolIndex::new();
        for (sid, key) in (10..).zip(&keys) {
            index.insert(key, sid);
        }
        assert_ne!(index.slots[0], 0);
        for (sid, key) in (10..).zip(&keys) {
            assert_eq!(index.find(key, |_| true), Some(sid as SymbolId));
        }
    }

    /// After `shrink_to`, the index holds as many entries as its capacity without growing, for a
    /// requested capacity that is smaller than the one the kept slots give.
    #[rstest]
    fn index_holds_its_capacity_after_shrinking(#[values(0, 17, 32)] requested: usize) {
        let mut index = SymbolIndex::new();
        index.reserve(64);
        index.shrink_to(requested);
        let capacity = index.capacity();
        assert!(capacity >= requested);
        let keys: Vec<TextKey> = (0..capacity as u64)
            .map(|i| TextKey {
                len: 5,
                words: Some((i, 0)),
                hash: i.wrapping_mul(0x9e37_79b9_7f4a_7c15),
            })
            .collect();
        let first_sid = SymbolIndex::NUM_SYSTEM_SIDS as u32;
        for (sid, key) in (first_sid..).zip(&keys) {
            index.insert(key, sid);
        }
        assert_eq!(index.capacity(), capacity);
        for (sid, key) in (first_sid..).zip(&keys) {
            assert_eq!(index.find(key, |_| true), Some(sid as SymbolId));
        }
    }

    #[test]
    fn new_table_holds_only_system_symbols_and_sid_zero() {
        let table = WriterSymbolTable::new(IonVersion::v1_0);
        assert_eq!(table.sid_for("$ion"), Some(1));
        assert_eq!(table.text_for(1), Some("$ion"));
        assert!(table.sid_is_valid(0));
        assert_eq!(table.text_for(0), None);
        assert_eq!(table.len(), 10);
        assert_eq!(table.num_system_symbols(), SymbolIndex::NUM_SYSTEM_SIDS);
        assert_eq!(table.num_pending(), 0);
    }

    /// `system_sid_for` matches every system symbol's text to its SID, and `get_or_add` returns
    /// those SIDs without adding the text or making it pending, whether or not the table holds user
    /// symbols. Once the index is allocated, `get_or_add` also indexes each system symbol it looks
    /// up, so that its next lookup finds it there.
    #[rstest]
    #[case::fresh(0, false, false)]
    #[case::with_user_symbols(WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY * 2, false, true)]
    #[case::after_reset(WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY * 2, true, true)]
    fn system_symbols_are_found_by_text(
        #[case] num_user_symbols: usize,
        #[case] reset: bool,
        #[case] indexes_system_symbols: bool,
    ) -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        for i in 0..num_user_symbols {
            table.get_or_add(format!("s{i}"))?;
        }
        if reset {
            table.reset_for_reuse(usize::MAX, usize::MAX);
        }
        let len = table.len();
        let num_pending = table.num_pending();
        let num_indexed = table.ids_by_text.len();

        let system_symbols = IonVersion::v1_0.system_symbol_table().symbols_by_address;
        for (index, text) in system_symbols.iter().enumerate() {
            let sid = index + 1;
            assert_eq!(
                WriterSymbolTable::system_sid_for(IonVersion::v1_0, text),
                Some(sid),
                "{text}"
            );
            assert_eq!(table.sid_for(text), Some(sid), "{text}");
            assert_eq!(table.get_or_add(text)?, sid, "{text}");
        }
        assert_eq!(table.len(), len);
        assert_eq!(table.num_pending(), num_pending);
        let num_newly_indexed = if indexes_system_symbols {
            system_symbols.len()
        } else {
            0
        };
        assert_eq!(table.ids_by_text.len(), num_indexed + num_newly_indexed);
        // A second lookup of each system symbol finds the same SID and indexes nothing more.
        for (index, text) in system_symbols.iter().enumerate() {
            assert_eq!(table.get_or_add(text)?, index + 1, "{text}");
        }
        assert_eq!(table.ids_by_text.len(), num_indexed + num_newly_indexed);
        assert_eq!(table.num_pending(), num_pending);
        assert_eq!(table.get_or_add("next")?, len);
        Ok(())
    }

    /// The first `get_or_add` of user text allocates the index and draws its keys, and indexes the
    /// text with those keys, so that later lookups find it.
    #[rstest]
    #[case::short("foo")]
    #[case::long("a symbol longer than sixteen bytes")]
    fn index_is_allocated_by_the_first_get_or_add_of_user_text(
        #[case] text: &str,
    ) -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        assert_eq!(table.ids_by_text.capacity(), 0);
        table.reset_for_reuse(usize::MAX, usize::MAX);
        assert_eq!(table.ids_by_text.capacity(), 0);
        assert_eq!(table.sid_for(text), None);
        assert_eq!(table.get_or_add("name")?, 4);
        assert_eq!(table.ids_by_text.capacity(), 0);

        assert_eq!(table.get_or_add(text)?, 10);
        assert!(table.ids_by_text.capacity() >= WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY);
        assert_eq!(table.sid_for(text), Some(10));
        assert_eq!(table.get_or_add(text)?, 10);
        assert_eq!(table.len(), 11);
        Ok(())
    }

    fn seed_words(seed: &TextKeySeed) -> (u64, u64, u64) {
        (seed.first, seed.second, seed.third)
    }

    /// A table uses the placeholder keys until its index is allocated, and keeps the keys it draws
    /// then across resets, including one that shrinks the index.
    #[test]
    fn keys_are_drawn_when_the_index_is_allocated_and_kept() -> IonResult<()> {
        let placeholder = seed_words(&TextKeySeed::PLACEHOLDER);
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        table.get_or_add("name")?;
        assert_eq!(seed_words(&table.text_key_seed), placeholder);

        for i in 0..WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY * 2 {
            table.get_or_add(format!("s{i}"))?;
        }
        let drawn = seed_words(&table.text_key_seed);
        assert_ne!(drawn, placeholder);
        table.reset_for_reuse(usize::MAX, usize::MAX);
        assert!(table.ids_by_text.capacity() > WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY);
        table.reset_for_reuse(0, 0);
        assert_eq!(
            table.ids_by_text.capacity(),
            WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY
        );
        assert_eq!(table.get_or_add("foo")?, 10);
        assert_eq!(seed_words(&table.text_key_seed), drawn);
        Ok(())
    }

    /// A 64-byte text whose bytes 32..40 are the mix of its first chunk under `seed`, and a copy
    /// that differs in byte 40.
    fn texts_built_from_the_chunk_mix(seed: &TextKeySeed) -> (Vec<u8>, Vec<u8>) {
        let mut text: Vec<u8> = (0..64).map(|i| b'a' + i % 26).collect();
        let first_mix = multiply_mix(
            seed.first ^ read_u64_le(&text, 0),
            seed.third ^ read_u64_le(&text, 8),
        );
        text[32..40].copy_from_slice(&first_mix.to_le_bytes());
        let mut other = text.clone();
        other[40] ^= 1;
        (text, other)
    }

    /// A 40-byte text whose bytes 8..16 are `seed.third`, and a copy that differs in byte 0.
    fn texts_built_from_the_chunk_constant(seed: &TextKeySeed) -> (Vec<u8>, Vec<u8>) {
        let mut text = vec![b'x'; 40];
        text[8..16].copy_from_slice(&seed.third.to_le_bytes());
        let mut other = text.clone();
        other[0] ^= 1;
        (text, other)
    }

    /// The keys change how every byte range of long text is mixed. Each case builds two texts from
    /// `seed` that differ in one byte outside the last 16; `seed` leaves that byte out of the hash,
    /// and `other_seed` mixes it in.
    #[rstest]
    #[case::chunk_mix(texts_built_from_the_chunk_mix)]
    #[case::chunk_constant(texts_built_from_the_chunk_constant)]
    fn long_text_hash_is_keyed(#[case] build_texts: fn(&TextKeySeed) -> (Vec<u8>, Vec<u8>)) {
        let seed = TextKeySeed::from_random(1);
        let other_seed = TextKeySeed::from_random(2);
        let (text, other) = build_texts(&seed);
        assert_eq!(hash_long_text(&text, &seed), hash_long_text(&other, &seed));
        assert_ne!(
            hash_long_text(&text, &other_seed),
            hash_long_text(&other, &other_seed)
        );
    }

    /// Under fixed keys, the hash of long text has a fixed value. The hash uses only `u64` and
    /// `u128` arithmetic, so the value does not depend on the target's pointer width.
    #[test]
    fn long_text_hash_has_a_known_value() {
        let text = "a symbol longer than sixteen bytes";
        let hash = hash_long_text(text.as_bytes(), &TextKeySeed::from_random(1));
        assert_eq!(hash, 0x1b80_77dc_f5e5_bb29, "{hash:#018x}");
    }

    /// The index takes slot positions from the top bits of the hash, so the hashes of long text
    /// vary in their top 32 bits.
    #[test]
    fn long_text_hashes_vary_in_their_top_32_bits() {
        let seed = TextKeySeed::from_random(1);
        let top_bits: std::collections::HashSet<u32> = (0..1000)
            .map(|i| {
                let text = format!("a symbol longer than sixteen bytes {i}");
                (TextKey::new(&text, &seed).hash >> 32) as u32
            })
            .collect();
        assert!(top_bits.len() > 990, "{} distinct", top_bits.len());
    }

    /// Text that is close to a system symbol's is not one, so `get_or_add` gives it a new SID.
    #[rstest]
    #[case::empty("")]
    #[case::prefix("nam")]
    #[case::suffix("names")]
    #[case::case_variant("Name")]
    #[case::other_version_marker("$ion_1_1")]
    fn near_miss_text_is_not_a_system_symbol(#[case] text: &str) -> IonResult<()> {
        assert_eq!(
            WriterSymbolTable::system_sid_for(IonVersion::v1_0, text),
            None
        );
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        assert_eq!(table.get_or_add(text)?, 10);
        Ok(())
    }

    #[test]
    fn user_symbols_are_arena_backed_and_deduplicated() -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        let foo_sid = table.get_or_add("foo")?;
        let bar_sid = table.get_or_add("bar")?;

        assert_eq!(foo_sid, 10);
        assert_eq!(bar_sid, 11);
        assert_eq!(table.get_or_add("foo")?, foo_sid);
        assert_eq!(table.sid_for("bar"), Some(bar_sid));
        assert_eq!(table.text_for(foo_sid), Some("foo"));
        assert!(table.texts.arena.ends_with("foobar"));
        assert_eq!(table.num_pending(), 2);
        assert_eq!(
            table.pending_texts().collect::<Vec<_>>(),
            [Some("foo"), Some("bar")]
        );
        Ok(())
    }

    #[test]
    fn empty_text_is_a_regular_user_symbol() -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        assert_eq!(table.sid_for(""), None);
        let sid = table.get_or_add("")?;
        assert_eq!(sid, 10);
        assert_eq!(table.sid_for(""), Some(sid));
        assert_eq!(table.text_for(sid), Some(""));
        Ok(())
    }

    #[test]
    fn pending_symbols_begin_after_the_last_reset() -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        table.get_or_add("foo")?;
        table.reset_num_pending();
        table.get_or_add("foo")?;
        table.get_or_add("bar")?;

        assert_eq!(table.num_pending(), 1);
        assert_eq!(table.pending_texts().collect::<Vec<_>>(), [Some("bar")]);
        Ok(())
    }

    #[test]
    fn reset_for_reuse_keeps_system_symbols_and_discards_user_symbols() -> IonResult<()> {
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        table.get_or_add("foo")?;
        let entry_capacity = table.retained_capacity();
        let text_capacity = table.retained_text_capacity();

        table.reset_for_reuse(usize::MAX, usize::MAX);

        assert_eq!(table.sid_for("$ion"), Some(1));
        assert_eq!(table.sid_for("foo"), None);
        assert!(table.ids_by_text.is_empty());
        assert_eq!(table.len(), 10);
        assert_eq!(table.num_pending(), 0);
        assert_eq!(table.retained_capacity(), entry_capacity);
        assert_eq!(table.retained_text_capacity(), text_capacity);

        assert_eq!(table.get_or_add("foo")?, 10);
        assert_eq!(table.pending_texts().collect::<Vec<_>>(), [Some("foo")]);
        Ok(())
    }

    /// An index filled to its capacity retains exactly that capacity, so a reset whose symbol cap
    /// is that capacity keeps the index. `words` also holds the system SIDs, which do not count
    /// against the cap.
    #[test]
    fn reset_for_reuse_keeps_an_index_filled_to_the_cap() -> IonResult<()> {
        let cap = WriterSymbolTable::INITIAL_USER_SYMBOL_CAPACITY * 2;
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        for i in 0..cap {
            table.get_or_add(format!("s{i}"))?;
        }
        assert_eq!(table.ids_by_text.capacity(), cap);
        assert_eq!(table.ids_by_text.retained_capacity(), cap);

        table.reset_for_reuse(cap, usize::MAX);

        assert_eq!(table.ids_by_text.capacity(), cap);
        assert_eq!(table.ids_by_text.retained_capacity(), cap);
        Ok(())
    }

    #[rstest]
    #[case::neither_cap_exceeded(1, 0, false, false)]
    #[case::symbol_cap_only(128, 0, true, false)]
    #[case::text_cap_only(1, 4096, false, true)]
    #[case::both_caps(128, 4096, true, true)]
    fn reset_for_reuse_caps_storage_independently(
        #[case] short_symbols: usize,
        #[case] long_text_len: usize,
        #[case] expect_symbols_released: bool,
        #[case] expect_text_released: bool,
    ) -> IonResult<()> {
        const MAX_SYMBOLS: usize = 64;
        const MAX_TEXT_BYTES: usize = 1024;
        let mut table = WriterSymbolTable::new(IonVersion::v1_0);
        for i in 0..short_symbols {
            table.get_or_add(format!("s{i}"))?;
        }
        if long_text_len > 0 {
            table.get_or_add("x".repeat(long_text_len))?;
        }
        let symbol_capacity = table.retained_capacity();
        let text_capacity = table.retained_text_capacity();
        assert_eq!(symbol_capacity > MAX_SYMBOLS, expect_symbols_released);
        assert_eq!(text_capacity > MAX_TEXT_BYTES, expect_text_released);

        table.reset_for_reuse(MAX_SYMBOLS, MAX_TEXT_BYTES);

        if expect_symbols_released {
            assert!(table.retained_capacity() <= MAX_SYMBOLS);
        } else {
            assert_eq!(table.retained_capacity(), symbol_capacity);
        }
        if expect_text_released {
            assert!(table.retained_text_capacity() <= MAX_TEXT_BYTES);
        } else {
            assert_eq!(table.retained_text_capacity(), text_capacity);
        }
        assert_eq!(table.sid_for("$ion"), Some(1));
        assert_eq!(table.len(), 10);
        assert_eq!(table.get_or_add("foo")?, 10);
        Ok(())
    }
}
