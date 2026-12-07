#![deny(rustdoc::broken_intra_doc_links)]
#![deny(rustdoc::private_intra_doc_links)]
#![deny(rustdoc::bare_urls)]
#![deny(rust_2018_idioms)]
// Warn if example code in the doc tests contains unused imports/variables
#![doc(test(attr(warn(unused))))]
//! # Reading and writing `Element`s
//!
//! The [Element] API offers a convenient way to read and write Ion data when its exact shape is
//! not known ahead of time.
//!
//! Each `Element` represents an `(annotations, value)` pair. If the value is a container (an Ion
//! `list`, `sexp`, or `struct`), then it will contain its own collection of `Element`s. `Element`s
//! can be nested to arbitrary depth, but parsing text, converting read values to `Element`s, and
//! writing with a managed writer limit how deeply they may be nested; see
//! [Nesting limit](#nesting-limit).
//!
//! ## Constructing an `Element`
//!
//! ### From text Ion
//! The [Element::read_one] method will parse the provided data and requires that it contain exactly
//! one Ion value.
//! ```
//! # use ion_rs::IonResult;
//! # fn main() -> IonResult<()> {
//! use ion_rs::{Element, IonType};
//! let ion_data = "[1, 2, 3]";
//! let element = Element::read_one(ion_data)?;
//! assert_eq!(element.ion_type(), IonType::List);
//! # Ok(())
//! # }
//! ```
//!
//! [Element::read_all] will read any number of Ion values and return them as a [`Sequence`].
//!
//! [Element::read_first] will read the first Ion value without requiring that the stream have
//! exactly one value.
//!
//! ### From a Rust value
//! Most Rust primitives implement `Into<Element>`, allowing them to be converted to an Ion [Element]
//! directly.
//! ```
//! # use ion_rs::IonResult;
//! # fn main() -> IonResult<()> {
//! use ion_rs::Element;
//!
//! let int: Element = 5.into();
//! assert_eq!(Element::read_one("5")?, int);
//!
//! let boolean: Element = true.into();
//! assert_eq!(Element::read_one("true")?, boolean);
//!
//! let string: Element = "hello".into();
//! assert_eq!(Element::read_one("\"hello\"")?, string);
//!
//! let ion_version_marker: &[u8] = &[0xE0, 0x01, 0x00, 0xEA]; // Ion 1.0 version marker
//! let blob: Element = ion_version_marker.into();
//! assert_eq!(Element::read_one("{{4AEA6g==}}")?, blob);
//! # Ok(())
//! # }
//! ```
//!
//! ### Using macros
//!
//! When constructing a container [Element], you can use the [`ion_list!`], [`ion_sexp!`],
//! and [`ion_struct!`] macros.
//!
//! ```
//! # use ion_rs::IonResult;
//! # fn main() -> IonResult<()> {
//! use ion_rs::{Element, ion_list, ion_sexp, ion_struct};
//!
//! // Variable names are allowed
//! let six = 6i64;
//! let list: Element = ion_list! [true, six, "foo"].into();
//! assert_eq!(Element::read_one("[true, 6, \"foo\"]")?, list);
//!
//! // Nested use of macros is allowed
//! // Notice that ion_sexp! uses ()s without commas
//! let sexp: Element = ion_sexp! (true six ion_list!["foo", "bar"]).into();
//! assert_eq!(Element::read_one("(true 6 [\"foo\", \"bar\"])")?, sexp);
//!
//! let field_name = "bar";
//! let struct_: Element = ion_struct! {
//!   "foo": six,
//!   field_name: false
//! }.into();
//! assert_eq!(Element::read_one("{foo: 6, bar: false}")?, struct_);
//! # Ok(())
//! # }
//! ```
//!
//! ### From a stream
//!
//! ```no_run
//! # use ion_rs::IonResult;
//! # fn main() -> IonResult<()> {
//! use ion_rs::Element;
//! use std::fs::File;
//! let ion_file = File::open("/foo/bar/baz.ion").unwrap();
//! // A simple pretty-printer
//! for element in Element::iter(ion_file)? {
//!     println!("{}", element?)
//! }
//! # Ok(())
//! # }
//! ```
//!
//! ### Nesting limit
//!
//! By default, a container whose children are nested more than 64 levels deep is rejected with an
//! error by the text parser, by lazy binary navigation, by conversions of values read from a stream
//! to `Element`, `Value`, `Sequence`, or `Struct`, and by managed writers. Lazy binary navigation
//! returns the error when the container is read, by `LazyValue::read` or a method that calls it
//! such as `LazyStruct::get`, not when the container is reached with `Reader::next` or a
//! container's iterator. Depth counts from the top-level value of the input, including when a
//! nested value is converted to an `Element` or written to a writer. Serde deserialization of
//! binary input reads lists, s-expressions, and structs with `LazyValue::read`, so it is limited
//! too. With a limit greater than 255, lazy binary navigation never returns the error, because
//! binary values store their depth in a `u8` that saturates at 255; conversions still check the
//! limit. Raw writers and `Display` do not check the limit.
//!
//! To change this limit, set the `ION_RS_MAX_READ_WRITE_DEPTH` environment variable to a base-10
//! integer when building `ion-rs`, for example in the `[env]` table of your project's
//! `.cargo/config.toml`. Reading and writing recurse at least once per level of nesting, so a
//! higher limit needs a correspondingly larger thread stack. A writer can be given a lower limit
//! with [`WriteConfig::with_max_depth`], but nothing at runtime can raise it.
//!
//! A depth error from a managed writer does not roll back the field names and enclosing containers
//! it has already encoded, so the writer's pending output is unusable and the writer should be
//! discarded. Methods that return their output only on success, such as [`Element::encode_as`],
//! are not affected.
//!
//! ## Traversing an `Element`
//!
//! ```
//! # use ion_rs::IonResult;
//! # fn main() -> IonResult<()> {
//! use ion_rs::{Element, Value, ion_list, ion_struct};
//! let element: Element = ion_struct! {
//!   "foo": "hello",
//!   "bar": true,
//!   "baz": ion_list! [4, 5, 6]
//! }
//! .into();
//!
//! if let Value::Struct(s) = element.value() {
//!     if let Some(Value::List(l)) = s.get("baz").map(|b| b.value()) {
//!         for (index, element) in l.elements().enumerate() {
//!             println!("{}. {}", index + 1, element);
//!             // 1) 4
//!             // 2) 5
//!             // 3) 6
//!         }
//!     }
//! }
//! # Ok(())
//! # }
//! ```

// XXX this top-level import is required because of the macro factoring of rstest_reuse
// XXX Clippy incorrectly indicates that this is redundant
#[cfg(test)]
#[allow(unused_imports)]
#[allow(clippy::single_component_path_imports)]
use rstest_reuse;

// Exposed to allow benchmark comparisons between the 1.0 primitives and 1.1 primitives
#[cfg(feature = "experimental-reader-writer")]
pub use catalog::{Catalog, EmptyCatalog, MapCatalog};
pub use element::builders::{SequenceBuilder, StructBuilder};
#[cfg(feature = "experimental-reader-writer")]
pub use element::{element_writer::ElementWriter, reader::ElementReader};
pub use element::{Annotations, Element, IntoAnnotatedElement, IntoAnnotations, Sequence, Value};
pub use ion_data::IonData;
pub use lazy::streaming_raw_reader::IonInput;
pub use location::SourceLocation;

#[doc(inline)]
pub use result::{
    ApplicationError, ConversionOperationError, ConversionOperationResult, IonError, IonResult,
};
#[cfg(feature = "experimental-reader-writer")]
pub use shared_symbol_table::SharedSymbolTable;
pub use symbol_ref::SymbolRef;
#[doc(inline)]
pub use types::{
    decimal::Decimal, Blob, Bytes, Clob, Int, IonType, List, Null, SExp, Str, Struct, Symbol,
    Timestamp, TimestampPrecision, UInt,
};
pub mod decimal {
    //! Types for working with Ion decimal coefficients.
    pub use crate::types::decimal::{Coefficient, Sign};
}
pub mod timestamp {
    //! The [`TimestampBuilder`] returned by [`Timestamp::with_year`](crate::Timestamp::with_year)
    //! and [`Timestamp::with_ymd`](crate::Timestamp::with_ymd).
    pub use crate::types::timestamp::TimestampBuilder;
}
#[cfg(feature = "experimental-reader-writer")]
pub use types::SymbolId;
#[cfg(not(feature = "experimental-reader-writer"))]
pub(crate) use types::SymbolId;

#[cfg(feature = "experimental-tooling-apis")]
pub use crate::text::text_formatter::{FmtValueFormatter, IoValueFormatter};

// Private modules that serve to organize implementation details.
pub(crate) mod binary;
pub(crate) mod catalog;
pub(crate) mod constants;
mod ion_data;
mod raw_symbol_ref;
mod shared_symbol_table;
mod symbol_ref;
mod symbol_table;
mod text;

// Publicly-visible modules with nested items which users may choose to import
mod element;
pub(crate) mod result;
mod types;

mod position;
mod read_config;
#[cfg(feature = "experimental-serde")]
pub mod serde;

#[cfg(feature = "experimental-ion-hash")]
pub mod ion_hash;
pub(crate) mod lazy;
mod location;
mod write_config;

#[cfg(feature = "experimental-reader-writer")]
pub use crate::lazy::any_encoding::AnyEncoding;
#[cfg(not(feature = "experimental-reader-writer"))]
pub(crate) use crate::lazy::any_encoding::AnyEncoding;

#[cfg(feature = "experimental-tooling-apis")]
pub use crate::lazy::decoder::{HasRange, HasSpan};
#[cfg(not(feature = "experimental-tooling-apis"))]
pub(crate) use crate::lazy::decoder::{HasRange, HasSpan};

#[cfg(feature = "experimental-tooling-apis")]
pub use crate::lazy::span::Span;
#[cfg(not(feature = "experimental-tooling-apis"))]
pub(crate) use crate::lazy::span::Span;
macro_rules! v1_x_reader_writer {
    ($visibility:vis) => {
       #[allow(unused_imports)]
        $visibility use crate::{
            lazy::streaming_raw_reader::{IonSlice, IonStream},
            lazy::decoder::Decoder,
            lazy::encoder::Encoder,
            lazy::encoder::Reusable,
            lazy::encoding::Encoding,
            lazy::encoder::annotate::Annotatable,
            lazy::encoder::write_as_ion::WriteAsIon,
            lazy::encoder::writer::Writer,
            lazy::reader::Reader,
            raw_symbol_ref::RawSymbolRef,
            symbol_table::{SymbolTable, WriterSymbolTable},
            lazy::value::LazyValue,
            lazy::value_ref::ValueRef,
            lazy::r#struct::{LazyStruct, LazyField},
            lazy::sequence::{LazyList, LazySExp},
            lazy::encoder::value_writer::{AnnotatableWriter, ValueWriter, ContextWriter, StructWriter, SequenceWriter},
            lazy::any_encoding::IonEncoding,
            lazy::expanded::EncodingContext,
            lazy::any_encoding::IonVersion,
            lazy::binary::raw::reader::LazyRawBinaryReader_1_0,
        };
    };
}

pub use crate::write_config::WriteConfig;

macro_rules! v1_0_reader_writer {
    ($visibility:vis) => {
        #[allow(unused_imports)]
        $visibility use crate::{
            lazy::encoder::writer::{BinaryWriter_1_0 as BinaryWriter, TextWriter_1_0 as TextWriter},
            text::whitespace_config::{CompactText, LinesText, PrettyText},
        };
    };
}

macro_rules! v1_x_tooling_apis {
    ($visibility:vis) => {
        #[allow(unused_imports)]
        $visibility use crate::{
            lazy::raw_stream_item::RawStreamItem,
            lazy::any_encoding::{
                LazyRawAnyVersionMarker, LazyRawAnyVersionMarkerKind,
                LazyRawAnyValue, LazyRawValueKind,
                LazyRawAnyList, LazyRawListKind,
                LazyRawAnySExp, LazyRawSExpKind,
                LazyRawAnyStruct, LazyRawStructKind,
                LazyRawAnyFieldName, LazyRawFieldNameKind,
            },
            lazy::decoder::{
                LazyRawSequence,
                LazyRawStruct,
                LazyRawFieldExpr,
                LazyRawFieldName,
                LazyRawValue,
                LazyRawReader,
                RawVersionMarker,
                LazyRawContainer,
            },
            lazy::encoder::{
                LazyRawWriter,
            },
            lazy::encoder::value_writer_config::{
                ValueWriterConfig,
                ContainerEncoding,
                SymbolValueEncoding,
                AnnotationsEncoding,
                FieldNameEncoding,
            },
            lazy::expanded::r#struct::{
                LazyExpandedStruct, ExpandedStructSource,
                LazyExpandedField,
                LazyExpandedFieldName,
                FieldExpr,
            },
            lazy::expanded::sequence::{ExpandedListSource, ExpandedSExpSource, LazyExpandedList, LazyExpandedSExp},
            lazy::expanded::{ExpandedStreamItem, LazyExpandedValue, ExpandingReader, ExpandedValueSource, ExpandedAnnotationsSource, ExpandedValueRef},
            lazy::system_stream_item::SystemStreamItem,
            lazy::system_reader::{SystemReader},
        };
    };
}

macro_rules! v1_0_tooling_apis {
    ($visibility:vis) => {
        #[allow(unused_imports)]
        $visibility use crate::{
            binary::uint::DecodedUInt,
            binary::var_int::VarInt,
            binary::var_uint::VarUInt,
            lazy::binary::binary_buffer::{BinaryBuffer, AnnotationsWrapper},
            lazy::binary::raw::type_descriptor::Header,
            lazy::raw_value_ref::RawValueRef,
            lazy::encoder::binary::v1_0::writer::LazyRawBinaryWriter_1_0 as RawBinaryWriter,
            lazy::encoder::text::v1_0::writer::LazyRawTextWriter_1_0 as RawTextWriter,
            lazy::binary::raw::sequence::{
                LazyRawBinaryList_1_0 as LazyRawBinaryList,
                LazyRawBinarySExp_1_0 as LazyRawBinarySExp
            },
            lazy::binary::raw::r#struct::{LazyRawBinaryStruct_1_0 as LazyRawBinaryStruct, LazyRawBinaryFieldName_1_0 as LazyRawBinaryFieldName},
            lazy::binary::raw::value::{
                BinaryValueLiteral,
                LazyRawBinaryValue_1_0 as LazyRawBinaryValue,
                LazyRawBinaryVersionMarker_1_0 as LazyRawBinaryVersionMarker,
                EncodedBinaryValueData_1_0 as EncodedBinaryValueData,
                EncodedBinaryAnnotations_1_0 as EncodedBinaryAnnotations
            },
        };
    };
}

#[cfg(feature = "experimental-reader-writer")]
v1_x_reader_writer!(pub);

#[cfg(not(feature = "experimental-reader-writer"))]
v1_x_reader_writer!(pub(crate));

#[cfg(feature = "experimental-tooling-apis")]
v1_x_tooling_apis!(pub);

#[cfg(not(feature = "experimental-tooling-apis"))]
v1_x_tooling_apis!(pub(crate));

pub mod v1_0 {
    #[cfg(feature = "experimental-tooling-apis")]
    v1_0_tooling_apis!(pub);

    #[cfg(not(feature = "experimental-tooling-apis"))]
    v1_0_tooling_apis!(pub(crate));

    #[cfg(feature = "experimental-reader-writer")]
    v1_0_reader_writer!(pub);

    #[cfg(not(feature = "experimental-reader-writer"))]
    v1_0_reader_writer!(pub(crate));

    pub use crate::lazy::encoding::{BinaryEncoding_1_0 as Binary, TextEncoding_1_0 as Text};
}

/// Whether or not the text spacing is generous/human-friendly or something more compact.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Default)]
#[non_exhaustive]
pub enum TextFormat {
    Compact,
    Lines,
    #[default]
    Pretty,
}

/// Early returns `Some(Err(_))` if the provided expression returns an `Err(_)`.
///
/// Acts as an ersatz `?` operator in methods that return `Option<IonResult<T>>`.
macro_rules! try_or_some_err {
    ($expr:expr) => {
        match $expr {
            Ok(v) => v,
            Err(e) => return Some(Err(e)),
        }
    };
}

pub(crate) use try_or_some_err;

/// Tries to get the next value from an expression of type `Option<Result<_>>`, early returning if
/// the expression is `None` or `Some(Err(_))`. This is useful in the context of iterator
/// implementations that produce an `Option<Result>>` and so cannot easily use the `?` operator.
///
/// If the expression evaluates to `None`, early returns `None`.
/// If the expression evaluates to `Some(Err(e))`, early returns `Some(Err(e))`.
/// If the expression evaluates to `Some(Ok(value))`, evaluates to `value`.
macro_rules! try_next {
    ($expr:expr) => {
        match $expr {
            Some(Ok(v)) => v,
            None => return None,
            Some(Err(e)) => return Some(Err(e)),
        }
    };
}

pub(crate) use try_next;
