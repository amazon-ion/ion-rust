use crate::raw_symbol_ref::{AsRawSymbolRef, RawSymbolRef};
use crate::result::IonFailure;
use crate::types::symbol::SymbolText;
use crate::{IonResult, Symbol};
use std::borrow::Borrow;
use std::cmp::Ordering;
use std::fmt::{Debug, Formatter};
use std::hash::{Hash, Hasher};

/// A reference to a fully resolved symbol. Like `Symbol` (a fully resolved symbol with a
/// static lifetime), a `SymbolRef` may have known or undefined text (i.e. `$0`).
#[derive(Clone, Copy)]
pub struct SymbolRef<'a> {
    repr: SymbolRefRepr<'a>,
}

#[derive(Clone, Copy)]
enum SymbolRefRepr<'a> {
    /// Text that no `Symbol` owns, such as symbol text in a text Ion stream.
    Text(&'a str),
    /// A `Symbol`, such as a symbol table entry. `to_owned` clones it, so text held in an `Arc`
    /// is shared instead of copied.
    Symbol(&'a Symbol),
}

/// The `Symbol` that `SymbolRef::with_unknown_text` refers to.
static UNKNOWN_TEXT: Symbol = Symbol {
    text: SymbolText::Unknown,
};

// `SymbolRef` is passed by value on reader and writer hot paths. Representing `$0` as a reference
// to `UNKNOWN_TEXT` instead of a third variant keeps it the size of a `&str`.
const _: () = assert!(size_of::<SymbolRef<'static>>() == size_of::<&str>());

impl Debug for SymbolRef<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.text().unwrap_or("$0"))
    }
}

impl<'a> SymbolRef<'a> {
    /// If this symbol has known text, returns `Some(&str)`. Otherwise, returns `None`.
    pub fn text(&self) -> Option<&'a str> {
        match self.repr {
            SymbolRefRepr::Text(text) => Some(text),
            SymbolRefRepr::Symbol(symbol) => symbol.text(),
        }
    }

    /// Constructs a `SymbolRef` with unknown text.
    pub fn with_unknown_text() -> Self {
        SymbolRef {
            repr: SymbolRefRepr::Symbol(&UNKNOWN_TEXT),
        }
    }

    /// Constructs a `SymbolRef` with the specified text.
    pub fn with_text(text: &'a str) -> SymbolRef<'a> {
        SymbolRef {
            repr: SymbolRefRepr::Text(text),
        }
    }

    pub fn to_owned(self) -> Symbol {
        match self.repr {
            SymbolRefRepr::Text(text) => Symbol::from(text),
            SymbolRefRepr::Symbol(symbol) => symbol.clone(),
        }
    }

    pub fn expect_text(&self) -> IonResult<&'a str> {
        match self.text() {
            Some(text) => Ok(text),
            None => IonResult::decoding_error("symbol has unknown text"),
        }
    }
}

// Equality, ordering, and hashing depend only on the text, not on whether a `Symbol` backs it.
impl PartialEq for SymbolRef<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.text() == other.text()
    }
}

impl Eq for SymbolRef<'_> {}

impl PartialOrd for SymbolRef<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SymbolRef<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.text().cmp(&other.text())
    }
}

impl<A> PartialEq<A> for SymbolRef<'_>
where
    A: AsSymbolRef,
{
    fn eq(&self, other: &A) -> bool {
        let other_symbol_ref = other.as_symbol_ref();
        self == &other_symbol_ref
    }
}

/// Allows a `SymbolRef` to be constructed from a source value. This enables non-symbol types to be
/// viewed as a symbol with little to no runtime overhead.
pub trait AsSymbolRef {
    fn as_symbol_ref(&self) -> SymbolRef<'_>;
}

// All text types can be viewed as a `SymbolRef`.
impl<A: AsRef<str>> AsSymbolRef for A {
    fn as_symbol_ref(&self) -> SymbolRef<'_> {
        SymbolRef::with_text(self.as_ref())
    }
}

impl Hash for SymbolRef<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self.text() {
            None => 0.hash(state),
            Some(text) => text.hash(state),
        }
    }
}

impl<'a> From<&'a str> for SymbolRef<'a> {
    fn from(text: &'a str) -> Self {
        SymbolRef::with_text(text)
    }
}

impl<'a> From<&'a Symbol> for SymbolRef<'a> {
    fn from(symbol: &'a Symbol) -> Self {
        SymbolRef {
            repr: SymbolRefRepr::Symbol(symbol),
        }
    }
}

// Note that this method panics if the SymbolRef has unknown text! This is unfortunate but is required
// in order to allow a HashMap<SymbolRef, _> to do lookups with a &str instead of a &SymbolRef
impl Borrow<str> for SymbolRef<'_> {
    fn borrow(&self) -> &str {
        self.text()
            .expect("cannot borrow a &str from a SymbolRef with unknown text")
    }
}

// Owned `Symbol` values can be viewed as a `SymbolRef`. Due to lifetime conflicts in the
// trait definitions, this cannot be achieved with `AsRef` or `Borrow`.
impl AsSymbolRef for Symbol {
    fn as_symbol_ref(&self) -> SymbolRef<'_> {
        SymbolRef::from(self)
    }
}

impl AsSymbolRef for &Symbol {
    fn as_symbol_ref(&self) -> SymbolRef<'_> {
        SymbolRef::from(*self)
    }
}

impl AsRawSymbolRef for SymbolRef<'_> {
    fn as_raw_symbol_ref(&self) -> RawSymbolRef<'_> {
        match self.text() {
            None => RawSymbolRef::SymbolId(0),
            Some(text) => RawSymbolRef::Text(text),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rstest::rstest;
    use std::sync::Arc;

    #[test]
    fn symbol_ref_with_text() {
        let symbol_ref = SymbolRef::with_text("foo");
        assert_eq!(Some("foo"), symbol_ref.text());
    }

    #[test]
    fn symbol_ref_with_unknown_text() {
        let symbol_ref = SymbolRef::with_unknown_text();
        assert_eq!(None, symbol_ref.text());
    }

    #[test]
    fn str_as_symbol_ref() {
        let symbol_ref: SymbolRef<'_> = "foo".as_symbol_ref();
        assert_eq!(Some("foo"), symbol_ref.text());
    }

    #[test]
    fn symbol_as_symbol_ref() {
        let symbol = Symbol::owned("foo");
        let symbol_ref: SymbolRef<'_> = symbol.as_symbol_ref();
        assert_eq!(Some("foo"), symbol_ref.text());
    }

    #[test]
    fn symbol_with_unknown_text_as_symbol_ref() {
        let symbol = Symbol::unknown_text();
        let symbol_ref: SymbolRef<'_> = symbol.as_symbol_ref();
        assert_eq!(None, symbol_ref.text());
    }

    /// A `SymbolRef` built from a `Symbol` converts back to a `Symbol` with the same storage.
    #[rstest]
    #[case::shared(Symbol::shared(Arc::from("foo")))]
    #[case::owned(Symbol::owned("longer than the inline capacity"))]
    #[case::inline(Symbol::owned("short"))]
    #[case::static_text(Symbol::static_text("static"))]
    #[case::unknown(Symbol::unknown_text())]
    fn to_owned_keeps_the_storage_kind(#[case] symbol: Symbol) {
        let owned = SymbolRef::from(&symbol).to_owned();
        assert_eq!(owned, symbol);
        assert_eq!(
            std::mem::discriminant(&owned.text),
            std::mem::discriminant(&symbol.text),
            "expected {symbol:?}, got {owned:?}"
        );
    }

    #[test]
    fn with_unknown_text_to_owned_is_unknown() {
        assert_eq!(
            SymbolRef::with_unknown_text().to_owned(),
            Symbol::unknown_text()
        );
    }

    #[test]
    fn to_owned_shares_the_referenced_symbols_arc() {
        let symbol = Symbol::shared(Arc::from("foo"));
        let owned = SymbolRef::from(&symbol).to_owned();
        match (&symbol.text, &owned.text) {
            (SymbolText::Shared(original), SymbolText::Shared(copy)) => {
                assert!(Arc::ptr_eq(original, copy), "expected the same `Arc`")
            }
            _ => panic!("expected two Shared symbols, got {symbol:?} and {owned:?}"),
        }
    }

    fn hash_of(symbol_ref: SymbolRef<'_>) -> u64 {
        use std::collections::hash_map::DefaultHasher;
        let mut hasher = DefaultHasher::new();
        symbol_ref.hash(&mut hasher);
        hasher.finish()
    }

    /// A `Symbol`-backed `SymbolRef` compares by text with a `SymbolRef` of either representation.
    #[rstest]
    #[case::same_text(Symbol::shared(Arc::from("foo")), SymbolRef::with_text("foo"), true)]
    #[case::different_text(Symbol::shared(Arc::from("foo")), SymbolRef::with_text("bar"), false)]
    #[case::both_unknown(Symbol::unknown_text(), SymbolRef::with_unknown_text(), true)]
    #[case::empty_vs_unknown(Symbol::from(""), SymbolRef::with_unknown_text(), false)]
    #[case::unknown_vs_empty(Symbol::unknown_text(), SymbolRef::with_text(""), false)]
    fn symbol_backed_ref_compares_by_text(
        #[case] symbol: Symbol,
        #[case] other: SymbolRef<'_>,
        #[case] equal: bool,
    ) {
        let symbol_ref = SymbolRef::from(&symbol);
        assert_eq!(symbol_ref == other, equal, "{symbol_ref:?} == {other:?}");
        assert_eq!(symbol_ref.cmp(&other) == Ordering::Equal, equal);
        if equal {
            assert_eq!(hash_of(symbol_ref), hash_of(other));
        }
    }

    #[test]
    fn orders_by_text_across_representations() {
        let foo = Symbol::shared(Arc::from("foo"));
        let mut refs = [
            SymbolRef::with_text("quux"),
            SymbolRef::from(&foo),
            SymbolRef::with_unknown_text(),
            SymbolRef::with_text("bar"),
        ];
        refs.sort();
        let texts: Vec<_> = refs.iter().map(SymbolRef::text).collect();
        assert_eq!(texts, vec![None, Some("bar"), Some("foo"), Some("quux")]);
    }
}
