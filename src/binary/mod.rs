// Copyright Amazon.com, Inc. or its affiliates.

//! This module provides the necessary structures and logic to read values from a binary Ion
//! data stream.

// Public as a workaround for: https://github.com/amazon-ion/ion-rust/issues/484
pub mod constants;
pub mod decimal;
pub mod int;
pub mod timestamp;
pub(crate) mod type_code;
pub mod uint;
pub mod var_int;
pub mod var_uint;

pub use type_code::IonTypeCode;

/// Appends the first `length` bytes of `bytes` to `output`.
///
/// Copies all of `bytes` and then truncates. When the length of `bytes` is known at compile time
/// (an array, or a range of constant width), the copy compiles to plain stores, where a copy of
/// `length` bytes would be a call to `memcpy`.
#[inline]
pub(crate) fn push_prefix(output: &mut Vec<u8>, bytes: &[u8], length: usize) {
    debug_assert!(length <= bytes.len());
    let end = output.len() + length;
    output.extend_from_slice(bytes);
    output.truncate(end);
}
