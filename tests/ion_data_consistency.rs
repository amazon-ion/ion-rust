// Copyright Amazon.com, Inc. or its affiliates.

use ion_rs::{Element, IonData, Sequence};
use std::cmp::Ordering;
use std::fmt::Debug;

use std::fs::read;
use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::MAIN_SEPARATOR_STR as PATH_SEPARATOR;
use test_generator::test_resources;

/// Determines if the given file name is in the paths list.  This deals with platform
/// path separator differences from '/' separators in the path list.
#[inline]
fn contains_path(paths: &[&str], file_name: &str) -> bool {
    paths
        .iter()
        // TODO construct the paths in a not so hacky way
        .map(|p| p.replace('/', PATH_SEPARATOR))
        .any(|p| p == file_name)
}

const SKIP_LIST: &[&str] = &[
    "ion-tests/iontestdata/good/equivs/localSymbolTableAppend.ion",
    "ion-tests/iontestdata/good/equivs/localSymbolTableNullSlots.ion",
    // Timestamp limits fractional seconds to 18 digits.
    "ion-tests/iontestdata/good/equivs/timestampsLargeFractionalPrecision.ion",
];

#[test_resources("ion-tests/iontestdata/good/equivs/**/*.ion")]
#[test_resources("ion-tests/iontestdata/good/equivs/**/*.10n")]
fn ion_data_eq_ord_consistency(file_name: &str) {
    // Best-effort tests to check that Eq and Ord are consistent.

    if contains_path(SKIP_LIST, file_name) {
        println!("IGNORING: {file_name}");
        return;
    }
    let data = Element::read_all(read(file_name).unwrap()).unwrap();

    for (group_index, equiv_group) in data.iter().enumerate() {
        let sequence = equiv_group.as_sequence().unwrap();
        if equiv_group.annotations().contains("embedded_documents") {
            check_group(group_index, sequence, |el| {
                Element::read_all(el.as_string().unwrap())
                    .unwrap()
                    .into_iter()
                    .map(IonData::from)
                    .collect::<Vec<_>>()
            })
        } else {
            check_group(group_index, sequence, |el| IonData::from(el.clone()))
        }
    }
}

fn check_group<T: Ord + Debug + Hash>(
    group_index: usize,
    sequence: &Sequence,
    lifter_fn: impl Fn(&Element) -> T,
) {
    for (this_index, a) in sequence.into_iter().enumerate() {
        let this = lifter_fn(a);
        let this_hash = {
            let mut h = DefaultHasher::new();
            this.hash(&mut h);
            h.finish()
        };
        for (that_index, b) in sequence.into_iter().enumerate() {
            let that = lifter_fn(b);
            let that_hash = {
                let mut h = DefaultHasher::new();
                that.hash(&mut h);
                h.finish()
            };
            assert_eq!(this, that,
                       "in group {group_index}, index {this_index} ({this:?}) was not IonData::eq to index {that_index} ({that:?})"
            );
            assert_eq!(this.cmp(&that), Ordering::Equal,
                       "in group {group_index}, index {this_index} ({this:?}) was not Ordering::Equal to index {that_index} ({that:?})"
            );
            assert_eq!(this_hash, that_hash,
                       "in group {group_index}, index {this_index} ({this:?}) did not produce the same IonData::hash as index {that_index} ({that:?})"
            );
        }
    }
}

#[cfg(feature = "experimental-tooling-apis")]
mod assert_ion_eq {
    use ion_rs::{assert_ion_eq, Element};

    #[test]
    fn borrows_both_values_and_uses_ion_equivalence() {
        let a = Element::read_one("{x: nan, y: 1}").unwrap();
        let b = Element::read_one("{y: 1, x: nan}").unwrap();
        assert_ion_eq!(a, b,);
        assert_ion_eq!(a.value(), b.value());
    }

    #[test]
    fn only_evaluates_the_message_on_failure() {
        let mut calls = 0;
        assert_ion_eq!(Element::from(1), Element::from(1), "call {}", {
            calls += 1;
            calls
        });
        assert_eq!(calls, 0);
    }

    #[test]
    #[should_panic(expected = "left: 0e0\n right: -0e0")]
    fn distinguishes_signed_zero() {
        assert_ion_eq!(Element::from(0.0), Element::from(-0.0));
    }

    #[test]
    #[should_panic(expected = "record 7\n  left: 1\n right: 2")]
    fn reports_both_values_without_evaluating_them_again() {
        let mut values = [Element::from(1), Element::from(2)].into_iter();
        assert_ion_eq!(
            values.next().unwrap(),
            values.next().unwrap(),
            "record {}",
            7
        );
    }
}
