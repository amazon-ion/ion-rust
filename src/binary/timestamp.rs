// Copyright Amazon.com, Inc. or its affiliates.

use crate::binary::push_prefix;
use crate::binary::uint::left_aligned_be_bytes;
use crate::binary::var_int::{VarInt, VARINT_NEGATIVE_ZERO};
use crate::binary::var_uint::{self, VarUInt};
use crate::binary::IonTypeCode;
use crate::types::TimestampPrecision;
use crate::Timestamp;

/// The largest body length that can be written in the type descriptor's `L` field.
const MAX_INLINE_LENGTH: usize = 13;

/// A type descriptor with the timestamp type code and an `L` field of zero.
const TYPE_DESCRIPTOR: u8 = IonTypeCode::Timestamp.to_u8() << 4;

/// The `L` field value that means a VarUInt length follows the type descriptor.
const VAR_UINT_LENGTH: u8 = 0xE;

/// The number of bytes that the stores of a body can reach.
///
/// The longest body is 18 bytes: an offset and a year of up to two bytes each (the `Timestamp`
/// fields are too narrow to need more), five one-byte fields from month to second, a one-byte
/// fractional exponent, and an 8-byte coefficient. A coefficient is less than 10^18, so an 8-byte
/// coefficient never needs a sign byte.
///
/// The stores can reach one byte further because the coefficient is stored as an optional sign
/// byte followed by all 8 bytes of its [`left_aligned_be_bytes`] array. When the offset and year
/// each take two bytes and the coefficient needs a sign byte, that 8-byte store ends at byte 19.
const BODY_STORE_LENGTH: usize = 2 + 2 + 5 + 1 + 1 + size_of::<u64>();

// `write_timestamp_value` writes the body length as a one-byte VarUInt.
const _: () = assert!(BODY_STORE_LENGTH < 1 << 7);

/// The length of the longest header: a type descriptor followed by a one-byte VarUInt length. The
/// body starts at this index in the buffer.
const MAX_HEADER_LENGTH: usize = 2;

/// The number of bytes that [`write_timestamp_value`] copies: the longest header followed by the
/// bytes that the body's stores can reach.
const WINDOW_LENGTH: usize = MAX_HEADER_LENGTH + BODY_STORE_LENGTH;

/// The length of the buffer that the body is encoded into. A value starts at index 0 or at index
/// `MAX_HEADER_LENGTH - 1`, and a window of [`WINDOW_LENGTH`] bytes from either index stays in the
/// buffer.
pub(crate) const TIMESTAMP_BUFFER_LENGTH: usize = MAX_HEADER_LENGTH - 1 + WINDOW_LENGTH;

/// Appends a complete [binary Ion 1.0 timestamp] (type descriptor, length, and body) to `output`.
///
/// The body is encoded first, at index [`MAX_HEADER_LENGTH`] of a local buffer, because the header
/// depends on its length. A header that holds the length in its type descriptor is one byte, so the
/// value then starts at index `MAX_HEADER_LENGTH - 1`. The copy into `output` is always
/// [`WINDOW_LENGTH`] bytes, followed by a truncation to the value's length.
///
/// [binary Ion 1.0 timestamp]: https://amazon-ion.github.io/ion-docs/docs/binary.html#6-timestamp
pub(crate) fn write_timestamp_value(output: &mut Vec<u8>, timestamp: &Timestamp) {
    let mut buffer = [0u8; TIMESTAMP_BUFFER_LENGTH];
    let end = encode_body(&mut buffer, timestamp);
    let body_length = end - MAX_HEADER_LENGTH;
    let start = if body_length <= MAX_INLINE_LENGTH {
        let start = MAX_HEADER_LENGTH - 1;
        buffer[start] = TYPE_DESCRIPTOR | body_length as u8;
        start
    } else {
        buffer[0] = TYPE_DESCRIPTOR | VAR_UINT_LENGTH;
        buffer[1] = var_uint::END_FLAG | body_length as u8;
        0
    };
    push_prefix(output, &buffer[start..start + WINDOW_LENGTH], end - start);
}

/// Encodes the body of a [binary Ion 1.0 timestamp], without its type descriptor or length, into
/// `buffer`. Returns the body. Ion hashing uses this; the binary writer uses
/// [`write_timestamp_value`].
///
/// [binary Ion 1.0 timestamp]: https://amazon-ion.github.io/ion-docs/docs/binary.html#6-timestamp
#[cfg(any(test, feature = "experimental-ion-hash"))]
pub(crate) fn encode_timestamp_body<'a>(
    buffer: &'a mut [u8; TIMESTAMP_BUFFER_LENGTH],
    timestamp: &Timestamp,
) -> &'a [u8] {
    let end = encode_body(buffer, timestamp);
    &buffer[MAX_HEADER_LENGTH..end]
}

/// Encodes the body of a timestamp into `buffer` at index [`MAX_HEADER_LENGTH`], and returns the
/// index after its end.
///
/// Every field is a fixed-length store into the buffer, followed by an advance by the field's
/// encoded length. The next field overwrites any bytes past the end of the previous one.
fn encode_body(buffer: &mut [u8; TIMESTAMP_BUFFER_LENGTH], timestamp: &Timestamp) -> usize {
    let mut position = MAX_HEADER_LENGTH;

    // Ion 1.0 binary encodes timestamp fields in UTC.
    let (year, month, day, hour, minute) = timestamp.utc_fields();

    // An unknown offset is a negative zero.
    let offset = match timestamp.offset() {
        // A known offset is in -1439..=2655 minutes (the 12-bit field's range, less the unknown
        // sentinel), so the cast is lossless and the magnitude is within `encode_i14`'s bound.
        // `types::timestamp` asserts this bound at compile time.
        Some(offset_minutes) => VarInt::encode_i14(offset_minutes as i16),
        None => ([VARINT_NEGATIVE_ZERO, 0], 1),
    };
    put(buffer, &mut position, offset);
    // `utc_fields` limits the year to the 14 bits of the year field, within `encode_u14`'s bound.
    // `types::timestamp` asserts this bound at compile time.
    put(buffer, &mut position, VarUInt::encode_u14(year));

    // Each of these fields is less than 2^7, so its VarUInt is one byte.
    let mut put_small = |value: u8| put(buffer, &mut position, ([var_uint::END_FLAG | value], 1));

    let precision = timestamp.precision();
    if precision > TimestampPrecision::Year {
        put_small(month);
        if precision > TimestampPrecision::Month {
            put_small(day);
            if precision > TimestampPrecision::Day {
                put_small(hour);
                put_small(minute);
                if precision > TimestampPrecision::HourAndMinute {
                    put_small(timestamp.second() as u8);
                    if let Some((coefficient, digits)) = timestamp.fractional_seconds_coefficient()
                    {
                        put_fraction(buffer, &mut position, coefficient, digits);
                    }
                }
            }
        }
    }

    position
}

/// Stores the fractional seconds as a binary Ion decimal with the given coefficient and exponent
/// `-digits`.
fn put_fraction(
    buffer: &mut [u8; TIMESTAMP_BUFFER_LENGTH],
    position: &mut usize,
    coefficient: u64,
    digits: u8,
) {
    // The 5-bit digit count always fits in `encode_i14`.
    put(buffer, position, VarInt::encode_i14(-(digits as i16)));

    // The coefficient is an Int: a sign-and-magnitude big-endian integer whose leading bit is the
    // sign. A magnitude whose leading bit is set needs a zero byte in front of it. A zero
    // coefficient has no bytes, which is how Ion encodes a positive zero coefficient.
    let (magnitude, magnitude_length) = left_aligned_be_bytes(coefficient);
    let sign_byte_length = (magnitude[0] >> 7) as usize;
    put(buffer, position, ([0u8], sign_byte_length));
    put(buffer, position, (magnitude, magnitude_length));
}

/// Stores all `N` bytes at `position`, then advances `position` by `length`.
fn put<const N: usize>(
    buffer: &mut [u8; TIMESTAMP_BUFFER_LENGTH],
    position: &mut usize,
    (bytes, length): ([u8; N], usize),
) {
    debug_assert!(length <= N);
    buffer[*position..*position + N].copy_from_slice(&bytes);
    *position += length;
}

#[cfg(test)]
mod binary_timestamp_tests {
    use super::*;
    use crate::binary::decimal::DecimalBinaryEncoder;
    use crate::lazy::any_encoding::AnyEncoding;
    use crate::lazy::reader::Reader;
    use crate::result::IonResult;
    use crate::Decimal;
    use rstest::*;

    fn timestamp(text: &str) -> IonResult<Timestamp> {
        let mut reader = Reader::new(AnyEncoding, text)?;
        reader.expect_next()?.read()?.expect_timestamp()
    }

    /// Encodes the body field by field through `io::Write`, with the general-purpose `VarInt`,
    /// `VarUInt`, and decimal encoders. The fraction comes from the public `attoseconds()` and
    /// `fractional_seconds_scale()`, so that it does not depend on
    /// `fractional_seconds_coefficient()`, which the encoder uses. The UTC fields come from
    /// `to_utc()`, which shares `utc_fields()` with the encoder; `body_is_expected` checks
    /// bodies that cross a UTC year boundary against bytes computed by hand.
    fn reference_body(timestamp: &Timestamp) -> IonResult<Vec<u8>> {
        let mut body = vec![];
        let utc = timestamp.to_utc();
        match timestamp.offset() {
            Some(offset_minutes) => VarInt::write_i64(&mut body, offset_minutes as i64)?,
            None => VarInt::write_negative_zero(&mut body)?,
        };
        VarUInt::write_u64(&mut body, utc.year() as u64)?;
        let precision = timestamp.precision();
        if precision > TimestampPrecision::Year {
            VarUInt::write_u64(&mut body, utc.month() as u64)?;
        }
        if precision > TimestampPrecision::Month {
            VarUInt::write_u64(&mut body, utc.day() as u64)?;
        }
        if precision > TimestampPrecision::Day {
            VarUInt::write_u64(&mut body, utc.hour() as u64)?;
            VarUInt::write_u64(&mut body, utc.minute() as u64)?;
        }
        if precision > TimestampPrecision::HourAndMinute {
            VarUInt::write_u64(&mut body, utc.second() as u64)?;
            if let Some(scale) = timestamp.fractional_seconds_scale() {
                let coefficient = timestamp.attoseconds() / 10u64.pow(18 - scale as u32);
                body.encode_decimal(&Decimal::new(coefficient, -scale))?;
            }
        }
        Ok(body)
    }

    fn assert_body_matches_reference(timestamp: &Timestamp) -> IonResult<()> {
        let mut buffer = [0u8; TIMESTAMP_BUFFER_LENGTH];
        let body = encode_timestamp_body(&mut buffer, timestamp);
        let expected = reference_body(timestamp)?;
        assert_eq!(
            body,
            expected.as_slice(),
            "{timestamp}: {body:x?} != {expected:x?}"
        );
        Ok(())
    }

    #[rstest]
    // Each precision.
    #[case::year("2021T")]
    #[case::month("2021-06T")]
    #[case::day("2021-06-15")]
    #[case::minute("2021-06-15T12:30Z")]
    #[case::second("2021-06-15T12:30:45Z")]
    // Unknown offset, which is a negative zero.
    #[case::unknown_offset("2021-06-15T12:30:45-00:00")]
    // The boundary between one- and two-byte offsets is at 64 minutes.
    #[case::offset_63("2021-06-15T12:30+01:03")]
    #[case::offset_64("2021-06-15T12:30+01:04")]
    #[case::offset_minus_63("2021-06-15T12:30-01:03")]
    #[case::offset_minus_64("2021-06-15T12:30-01:04")]
    #[case::offset_max("2021-06-15T12:30+23:59")]
    #[case::offset_min("2021-06-15T12:30-23:59")]
    // The boundary between one- and two-byte years is at 128.
    #[case::year_127("0127-01-01T00:00Z")]
    #[case::year_128("0128-01-01T00:00Z")]
    #[case::year_9999("9999-12-31T23:59Z")]
    // A zero coefficient has no bytes.
    #[case::zero_fraction("2021-06-15T12:30:45.000Z")]
    // A coefficient whose leading bit is set needs a zero sign byte in front of it.
    #[case::coefficient_127("2021-06-15T12:30:45.127Z")]
    #[case::coefficient_128("2021-06-15T12:30:45.128Z")]
    #[case::coefficient_255("2021-06-15T12:30:45.255Z")]
    #[case::coefficient_256("2021-06-15T12:30:45.256Z")]
    #[case::coefficient_32767("2021-06-15T12:30:45.32767Z")]
    #[case::coefficient_32768("2021-06-15T12:30:45.32768Z")]
    #[case::smallest_fraction("2021-06-15T12:30:45.000000000000000001Z")]
    // A two-byte offset, a two-byte year, and a sign byte put the end of the 8-byte magnitude
    // store at `BODY_STORE_LENGTH`, the furthest that any store reaches.
    #[case::furthest_store("2021-06-15T12:30:45.128-05:00")]
    // The longest body.
    #[case::longest("2021-06-15T12:30:45.999999999999999999-23:59")]
    fn body_matches_reference(#[case] text: &str) -> IonResult<()> {
        assert_body_matches_reference(&timestamp(text)?)
    }

    /// The largest coefficient at each number of fractional digits.
    #[rstest]
    fn largest_coefficient_at_each_digit_count(
        #[values(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18)] digits: usize,
    ) -> IonResult<()> {
        let text = format!("2021-06-15T12:30:45.{}-05:00", "9".repeat(digits));
        assert_body_matches_reference(&timestamp(&text)?)
    }

    fn assert_body_is(timestamp: &Timestamp, expected: &[u8]) {
        let mut buffer = [0u8; TIMESTAMP_BUFFER_LENGTH];
        let body = encode_timestamp_body(&mut buffer, timestamp);
        assert_eq!(body, expected, "{timestamp}: {body:x?} != {expected:x?}");
    }

    /// Bodies whose UTC fields cross a year boundary, checked against bytes computed by hand.
    #[rstest]
    // Offset +60 (0xBC), year 0, then 12-31T23:30.
    #[case::utc_year_0("0001-01-01T00:30+01:00", &[0xBC, 0x80, 0x8C, 0x9F, 0x97, 0x9E])]
    // Offset -60 (0xFC), year 10000 (0x4E 0x90), then 01-01T00:30.
    #[case::utc_year_10000(
        "9999-12-31T23:30-01:00",
        &[0xFC, 0x4E, 0x90, 0x81, 0x81, 0x80, 0x9E]
    )]
    fn body_is_expected(#[case] text: &str, #[case] expected: &[u8]) -> IonResult<()> {
        assert_body_is(&timestamp(text)?, expected);
        Ok(())
    }

    /// The chrono conversions store a local year modulo 2^14, so converting one at either end of
    /// that range to UTC carries past it. The UTC year wraps to the 14-bit field, as in `to_utc`.
    #[cfg(feature = "experimental-chrono")]
    #[rstest]
    // Each body ends with second 0 (0x80) and the zero-coefficient decimal of chrono's nine
    // fractional digits (exponent -9, 0xC9).
    // Local 16383-12-31T23:30-01:00 is UTC year 2^14, which wraps to 0.
    #[case::carries_to_year_0(
        (16383, 12, 31, 23, 30),
        -3600,
        &[0xFC, 0x80, 0x81, 0x81, 0x80, 0x9E, 0x80, 0xC9]
    )]
    // Local 0000-01-01T00:30+01:00 is UTC year -1, which wraps to 16383 (0x7F 0xFF).
    #[case::borrows_to_year_16383(
        (0, 1, 1, 0, 30),
        3600,
        &[0xBC, 0x7F, 0xFF, 0x8C, 0x9F, 0x97, 0x9E, 0x80, 0xC9]
    )]
    fn chrono_year_outside_field_wraps_in_utc(
        #[case] (year, month, day, hour, minute): (i32, u32, u32, u32, u32),
        #[case] offset_seconds_east: i32,
        #[case] expected: &[u8],
    ) {
        use chrono::{FixedOffset, NaiveDate, TimeZone};
        let local = NaiveDate::from_ymd_opt(year, month, day)
            .and_then(|date| date.and_hms_opt(hour, minute, 0))
            .expect("the test date and time are valid");
        let date_time = FixedOffset::east_opt(offset_seconds_east)
            .and_then(|offset| offset.from_local_datetime(&local).single())
            .expect("the test offset and local time are valid");
        assert_body_is(&Timestamp::from(date_time), expected);
    }
}
