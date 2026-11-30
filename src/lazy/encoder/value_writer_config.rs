/// Configuration options available to Ion 1.1 value writers.
///
/// The default configuration aligns closely with Ion 1.0's encoding. All symbols, field names, and
/// annotations are added to the symbol table and encoded as symbol IDs.
#[derive(Copy, Clone)]
// This config is copied into a new value writer for every nested value, so its layout is on the hot
// path. Each copy must be read back by loads that each fall within a single earlier store: a load
// that spans more than one in-flight store cannot be forwarded from the store buffer and stalls
// until the stores reach the cache. All of the settings are packed into one `u32` so that a copy is
// a single 4-byte store and a single 4-byte load.
pub struct ValueWriterConfig {
    // Bits 0-1: `ContainerEncoding`. Bits 2-3: `SymbolValueEncoding`. Bits 4-5:
    // `AnnotationsEncoding`. Bits 6-7: `FieldNameEncoding`. Bits 16-31: the number of container
    // levels that may still be opened, counting the value this writer writes if it is a container:
    // `0` means the value may not be a container.
    //
    // Each encoding is stored as the 2-bit code that its `code` method returns, so each encoding
    // enum can have at most 4 variants.
    bits: u32,
}

impl std::fmt::Debug for ValueWriterConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ValueWriterConfig")
            .field("container_encoding", &self.container_encoding())
            .field("symbol_value_encoding", &self.symbol_value_encoding())
            .field("annotations_encoding", &self.annotations_encoding())
            .field("field_name_encoding", &self.field_name_encoding())
            .field("remaining_depth", &self.remaining_depth())
            .finish()
    }
}

const CONTAINER_SHIFT: u32 = 0;
const SYMBOL_VALUE_SHIFT: u32 = 2;
const ANNOTATIONS_SHIFT: u32 = 4;
const FIELD_NAME_SHIFT: u32 = 6;
const DEPTH_SHIFT: u32 = 16;
const FIELD_MASK: u32 = 0b11;

impl Default for ValueWriterConfig {
    fn default() -> Self {
        Self::binary()
    }
}

/// Configuration options for encoding containers.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
pub enum ContainerEncoding {
    /// The container's length will be prepended to its contents. This requires more work for the
    /// writer, but allows the reader to traverse the stream more quickly via skip-scanning.
    #[default]
    LengthPrefixed,
    /// The start and end of the container will be encoded as opcodes. This requires less work for
    /// the writer, but the reader will not be able to skip over the container.
    Delimited,
}

// ===== Symbol text encoding policies =====
//
// The types below are very similar to one another. They have been kept distinct for two reasons:
//   1. It makes code setting these options a bit more obvious/self-documenting.
//   2. It leaves the door open to adding distinctive new options to each individually.

/// Configuration options for encoding a struct field name.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
#[non_exhaustive]
pub enum SymbolValueEncoding {
    /// Add all symbol values to the symbol table and encode them as symbol IDs.
    #[default]
    SymbolIds,
    /// Do not add symbol values to the symbol table; write their text inline.
    /// Symbol values specified as symbol IDs will not be mapped to text.
    InlineText,
    /// If a symbol value is already in the symbol table, encode it as a symbol ID.
    /// If it is not already in the symbol table, encode its text inline.
    NewSymbolsAsInlineText,
}

/// Configuration options for encoding an annotations sequence.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
#[non_exhaustive]
pub enum AnnotationsEncoding {
    /// Add all annotations to the symbol table and encode them as symbol IDs.
    #[default]
    SymbolIds,
    /// Do not add annotations to the symbol table; write their text inline.
    /// Annotations specified as symbol IDs will not be mapped to text.
    InlineText,
    /// If an annotation is already in the symbol table, encode it as a symbol ID.
    /// If it is not already in the symbol table, encode its text inline.
    NewSymbolsAsInlineText,
}

/// Configuration options for encoding a struct field name.
#[derive(Copy, Clone, PartialEq, Eq, Debug, Default)]
#[non_exhaustive]
#[allow(clippy::enum_variant_names)]
pub enum FieldNameEncoding {
    /// Add all field names to the symbol table and encode them as symbol IDs.
    #[default]
    SymbolIds,
    /// Do not add field names to the symbol table; write their text inline.
    /// Field names specified as symbol IDs will not be mapped to text.
    InlineText,
    /// If a field name is already in the symbol table, encode it as a symbol ID.
    /// If it is not already in the symbol table, encode its text inline.
    NewSymbolsAsInlineText,
}

// The 2-bit codes that `ValueWriterConfig` stores for each encoding. Each match is exhaustive, so
// the compiler checks that every variant has a code. The decoding arms in the `ValueWriterConfig`
// getters are not checked by the compiler; `each_encoding_reads_back_from_its_setter` checks them.

impl ContainerEncoding {
    const fn code(self) -> u32 {
        match self {
            ContainerEncoding::LengthPrefixed => 0,
            ContainerEncoding::Delimited => 1,
        }
    }
}

impl SymbolValueEncoding {
    const fn code(self) -> u32 {
        match self {
            SymbolValueEncoding::SymbolIds => 0,
            SymbolValueEncoding::InlineText => 1,
            SymbolValueEncoding::NewSymbolsAsInlineText => 2,
        }
    }
}

impl AnnotationsEncoding {
    const fn code(self) -> u32 {
        match self {
            AnnotationsEncoding::SymbolIds => 0,
            AnnotationsEncoding::InlineText => 1,
            AnnotationsEncoding::NewSymbolsAsInlineText => 2,
        }
    }
}

impl FieldNameEncoding {
    const fn code(self) -> u32 {
        match self {
            FieldNameEncoding::SymbolIds => 0,
            FieldNameEncoding::InlineText => 1,
            FieldNameEncoding::NewSymbolsAsInlineText => 2,
        }
    }
}

impl ValueWriterConfig {
    /// Constructs a `ValueWriterConfig` that writes all symbol tokens as inline text.
    pub const fn text() -> Self {
        ValueWriterConfig::pack(
            ContainerEncoding::Delimited,
            SymbolValueEncoding::InlineText,
            AnnotationsEncoding::InlineText,
            FieldNameEncoding::InlineText,
            u16::MAX,
        )
    }

    /// Constructs a `ValueWriterConfig` that writes all symbol tokens as symbol IDs.
    pub const fn binary() -> Self {
        ValueWriterConfig::pack(
            ContainerEncoding::LengthPrefixed,
            SymbolValueEncoding::SymbolIds,
            AnnotationsEncoding::SymbolIds,
            FieldNameEncoding::SymbolIds,
            u16::MAX,
        )
    }

    const fn pack(
        container_encoding: ContainerEncoding,
        symbol_value_encoding: SymbolValueEncoding,
        annotations_encoding: AnnotationsEncoding,
        field_name_encoding: FieldNameEncoding,
        remaining_depth: u16,
    ) -> Self {
        ValueWriterConfig {
            bits: (remaining_depth as u32) << DEPTH_SHIFT,
        }
        .with_container_encoding(container_encoding)
        .with_symbol_value_encoding(symbol_value_encoding)
        .with_annotations_encoding(annotations_encoding)
        .with_field_name_encoding(field_name_encoding)
    }

    const fn field(&self, shift: u32) -> u32 {
        (self.bits >> shift) & FIELD_MASK
    }

    const fn with_field(mut self, shift: u32, code: u32) -> Self {
        debug_assert!(code <= FIELD_MASK);
        self.bits = (self.bits & !(FIELD_MASK << shift)) | (code << shift);
        self
    }

    pub const fn container_encoding(&self) -> ContainerEncoding {
        match self.field(CONTAINER_SHIFT) {
            0 => ContainerEncoding::LengthPrefixed,
            1 => ContainerEncoding::Delimited,
            // `ContainerEncoding::code` returns no other code.
            _ => ContainerEncoding::Delimited,
        }
    }

    pub const fn symbol_value_encoding(&self) -> SymbolValueEncoding {
        match self.field(SYMBOL_VALUE_SHIFT) {
            0 => SymbolValueEncoding::SymbolIds,
            1 => SymbolValueEncoding::InlineText,
            // Code 2. `SymbolValueEncoding::code` returns no other code.
            _ => SymbolValueEncoding::NewSymbolsAsInlineText,
        }
    }

    pub const fn field_name_encoding(&self) -> FieldNameEncoding {
        match self.field(FIELD_NAME_SHIFT) {
            0 => FieldNameEncoding::SymbolIds,
            1 => FieldNameEncoding::InlineText,
            // Code 2. `FieldNameEncoding::code` returns no other code.
            _ => FieldNameEncoding::NewSymbolsAsInlineText,
        }
    }

    pub const fn annotations_encoding(&self) -> AnnotationsEncoding {
        match self.field(ANNOTATIONS_SHIFT) {
            0 => AnnotationsEncoding::SymbolIds,
            1 => AnnotationsEncoding::InlineText,
            // Code 2. `AnnotationsEncoding::code` returns no other code.
            _ => AnnotationsEncoding::NewSymbolsAsInlineText,
        }
    }

    /// Returns `true` if this value writer will write nested containers with a delimited encoding.
    pub const fn has_delimited_containers(&self) -> bool {
        matches!(self.container_encoding(), ContainerEncoding::Delimited)
    }

    /// Configures this value writer will write nested containers using a delimited encoding. If it
    /// is `false`, nested containers will be length-prefixed.
    pub const fn with_delimited_containers(self) -> Self {
        self.with_container_encoding(ContainerEncoding::Delimited)
    }

    /// If `delimited_containers` is `true`, this value writer will write nested containers using
    /// a delimited encoding. If it is `false`, nested containers will be length-prefixed.
    pub const fn with_container_encoding(self, container_encoding: ContainerEncoding) -> Self {
        self.with_field(CONTAINER_SHIFT, container_encoding.code())
    }

    /// Configures this value writer to write symbol values and annotations with their UTF-8 text
    /// inline.
    pub const fn with_symbol_value_encoding(
        self,
        symbol_value_encoding: SymbolValueEncoding,
    ) -> Self {
        self.with_field(SYMBOL_VALUE_SHIFT, symbol_value_encoding.code())
    }

    /// Configures how this value writer will encode its annotations (if any).
    pub const fn with_annotations_encoding(
        self,
        annotations_encoding: AnnotationsEncoding,
    ) -> Self {
        self.with_field(ANNOTATIONS_SHIFT, annotations_encoding.code())
    }

    /// If this value writer is used to write a struct, the struct be configured to encode its
    /// field names according to the specified t`field_name_encoding`.
    pub const fn with_field_name_encoding(self, field_name_encoding: FieldNameEncoding) -> Self {
        self.with_field(FIELD_NAME_SHIFT, field_name_encoding.code())
    }

    /// The number of container levels that may still be opened.
    pub(crate) const fn remaining_depth(&self) -> u16 {
        (self.bits >> DEPTH_SHIFT) as u16
    }

    /// Allows `remaining_depth` levels of containers to be opened, counting the value this writer
    /// writes if it is a container: `0` means the value may not be a container.
    pub(crate) const fn with_remaining_depth(mut self, remaining_depth: u16) -> Self {
        self.bits =
            (self.bits & ((1 << DEPTH_SHIFT) - 1)) | ((remaining_depth as u32) << DEPTH_SHIFT);
        self
    }

    /// Returns the configuration for the children of a container this writer is about to open, or
    /// `None` if they would exceed the maximum depth.
    #[inline]
    pub(crate) fn enter_container(mut self) -> Option<Self> {
        if self.bits >> DEPTH_SHIFT == 0 {
            return None;
        }
        self.bits -= 1 << DEPTH_SHIFT;
        Some(self)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        AnnotationsEncoding, ContainerEncoding, FieldNameEncoding, SymbolValueEncoding,
        ValueWriterConfig,
    };
    use rstest::rstest;

    /// Every setting of a config, in the order of the `Debug` output.
    type Settings = (
        ContainerEncoding,
        SymbolValueEncoding,
        AnnotationsEncoding,
        FieldNameEncoding,
        u16,
    );

    fn settings(config: ValueWriterConfig) -> Settings {
        (
            config.container_encoding(),
            config.symbol_value_encoding(),
            config.annotations_encoding(),
            config.field_name_encoding(),
            config.remaining_depth(),
        )
    }

    /// A config in which every setting has a non-zero code, different from `text()`'s where it can
    /// be, and a depth whose upper byte is zero.
    fn all_fields_non_zero() -> ValueWriterConfig {
        ValueWriterConfig::pack(
            ContainerEncoding::Delimited,
            SymbolValueEncoding::NewSymbolsAsInlineText,
            AnnotationsEncoding::NewSymbolsAsInlineText,
            FieldNameEncoding::NewSymbolsAsInlineText,
            0x00FF,
        )
    }

    /// One setter and the value it is called with.
    #[derive(Clone, Copy, Debug)]
    enum Setting {
        Container(ContainerEncoding),
        SymbolValue(SymbolValueEncoding),
        Annotations(AnnotationsEncoding),
        FieldName(FieldNameEncoding),
        RemainingDepth(u16),
    }

    impl Setting {
        fn apply(self, config: ValueWriterConfig) -> ValueWriterConfig {
            match self {
                Setting::Container(value) => config.with_container_encoding(value),
                Setting::SymbolValue(value) => config.with_symbol_value_encoding(value),
                Setting::Annotations(value) => config.with_annotations_encoding(value),
                Setting::FieldName(value) => config.with_field_name_encoding(value),
                Setting::RemainingDepth(value) => config.with_remaining_depth(value),
            }
        }

        /// `settings` with this setting's value in place of its old one.
        fn replace_in(self, mut settings: Settings) -> Settings {
            match self {
                Setting::Container(value) => settings.0 = value,
                Setting::SymbolValue(value) => settings.1 = value,
                Setting::Annotations(value) => settings.2 = value,
                Setting::FieldName(value) => settings.3 = value,
                Setting::RemainingDepth(value) => settings.4 = value,
            }
            settings
        }
    }

    /// Each setter sets its setting to each of its values without changing any other setting,
    /// starting from `binary()`, `text()`, and `all_fields_non_zero()`.
    #[rstest]
    #[case::length_prefixed(Setting::Container(ContainerEncoding::LengthPrefixed))]
    #[case::delimited(Setting::Container(ContainerEncoding::Delimited))]
    #[case::symbol_value_ids(Setting::SymbolValue(SymbolValueEncoding::SymbolIds))]
    #[case::symbol_value_text(Setting::SymbolValue(SymbolValueEncoding::InlineText))]
    #[case::symbol_value_new_as_text(Setting::SymbolValue(
        SymbolValueEncoding::NewSymbolsAsInlineText
    ))]
    #[case::annotations_ids(Setting::Annotations(AnnotationsEncoding::SymbolIds))]
    #[case::annotations_text(Setting::Annotations(AnnotationsEncoding::InlineText))]
    #[case::annotations_new_as_text(Setting::Annotations(
        AnnotationsEncoding::NewSymbolsAsInlineText
    ))]
    #[case::field_name_ids(Setting::FieldName(FieldNameEncoding::SymbolIds))]
    #[case::field_name_text(Setting::FieldName(FieldNameEncoding::InlineText))]
    #[case::field_name_new_as_text(Setting::FieldName(FieldNameEncoding::NewSymbolsAsInlineText))]
    #[case::depth_zero(Setting::RemainingDepth(0))]
    #[case::depth_one(Setting::RemainingDepth(1))]
    #[case::depth_upper_byte(Setting::RemainingDepth(0xFF00))]
    #[case::depth_max(Setting::RemainingDepth(u16::MAX))]
    fn each_setter_changes_only_its_setting(#[case] setting: Setting) {
        for start in [
            ValueWriterConfig::binary(),
            ValueWriterConfig::text(),
            all_fields_non_zero(),
        ] {
            let config = setting.apply(start);
            assert_eq!(
                settings(config),
                setting.replace_in(settings(start)),
                "{setting:?} applied to {start:?}"
            );
        }
    }

    /// An array of every variant of `$enum`. The listed variants also form the patterns of an
    /// exhaustive `match`, so a new variant does not compile until it is listed.
    macro_rules! every_variant {
        ($enum:ident: $($variant:ident),+ $(,)?) => {{
            let _ = |value: $enum| match value {
                $($enum::$variant)|+ => {}
            };
            [$($enum::$variant),+]
        }};
    }

    /// Each getter decodes every variant that its setter encodes.
    #[test]
    fn each_encoding_reads_back_from_its_setter() {
        let config = ValueWriterConfig::binary();
        for value in every_variant!(ContainerEncoding: LengthPrefixed, Delimited) {
            assert_eq!(
                config.with_container_encoding(value).container_encoding(),
                value
            );
        }
        for value in
            every_variant!(SymbolValueEncoding: SymbolIds, InlineText, NewSymbolsAsInlineText)
        {
            assert_eq!(
                config
                    .with_symbol_value_encoding(value)
                    .symbol_value_encoding(),
                value
            );
        }
        for value in
            every_variant!(AnnotationsEncoding: SymbolIds, InlineText, NewSymbolsAsInlineText)
        {
            assert_eq!(
                config
                    .with_annotations_encoding(value)
                    .annotations_encoding(),
                value
            );
        }
        for value in
            every_variant!(FieldNameEncoding: SymbolIds, InlineText, NewSymbolsAsInlineText)
        {
            assert_eq!(
                config.with_field_name_encoding(value).field_name_encoding(),
                value
            );
        }
    }

    /// Every setting has a different value, so a getter printed under another setting's name
    /// changes the output.
    #[test]
    fn debug_lists_every_setting() {
        let config = ValueWriterConfig::binary()
            .with_container_encoding(ContainerEncoding::Delimited)
            .with_symbol_value_encoding(SymbolValueEncoding::InlineText)
            .with_annotations_encoding(AnnotationsEncoding::NewSymbolsAsInlineText)
            .with_remaining_depth(7);
        assert_eq!(
            format!("{config:?}"),
            "ValueWriterConfig { container_encoding: Delimited, \
             symbol_value_encoding: InlineText, annotations_encoding: NewSymbolsAsInlineText, \
             field_name_encoding: SymbolIds, remaining_depth: 7 }"
        );
    }

    #[test]
    fn binary_and_text_configs_have_their_settings() {
        let binary = ValueWriterConfig::binary();
        assert_eq!(
            settings(binary),
            (
                ContainerEncoding::LengthPrefixed,
                SymbolValueEncoding::SymbolIds,
                AnnotationsEncoding::SymbolIds,
                FieldNameEncoding::SymbolIds,
                u16::MAX,
            )
        );
        assert!(!binary.has_delimited_containers());
        let text = ValueWriterConfig::text();
        assert_eq!(
            settings(text),
            (
                ContainerEncoding::Delimited,
                SymbolValueEncoding::InlineText,
                AnnotationsEncoding::InlineText,
                FieldNameEncoding::InlineText,
                u16::MAX,
            )
        );
        assert!(text.has_delimited_containers());
    }

    /// The config fits in 4 bytes, so that copying it is one load and one store.
    #[test]
    fn config_is_four_bytes() {
        assert_eq!(std::mem::size_of::<ValueWriterConfig>(), 4);
    }

    /// The children keep every setting of their parent except the depth, which is one less.
    #[rstest]
    #[case::default_limit(u16::MAX, u16::MAX - 1)]
    #[case::one_level_left(1, 0)]
    fn enter_container_passes_the_remaining_depth_to_children(
        #[values(
            ValueWriterConfig::binary(),
            ValueWriterConfig::text(),
            all_fields_non_zero()
        )]
        start: ValueWriterConfig,
        #[case] remaining_depth: u16,
        #[case] expected_for_children: u16,
    ) {
        let parent = start.with_remaining_depth(remaining_depth);
        let children = parent
            .enter_container()
            .expect("the container should be allowed");
        assert_eq!(
            settings(children),
            Setting::RemainingDepth(expected_for_children).replace_in(settings(parent))
        );
    }

    #[rstest]
    fn enter_container_rejects_a_container_with_no_remaining_depth(
        #[values(ValueWriterConfig::binary(), ValueWriterConfig::text())] start: ValueWriterConfig,
    ) {
        let config = start.with_remaining_depth(0);
        assert!(config.enter_container().is_none());
    }

    #[test]
    fn default_allows_u16_max_levels_of_containers() {
        assert_eq!(ValueWriterConfig::default().remaining_depth(), u16::MAX);
    }
}
