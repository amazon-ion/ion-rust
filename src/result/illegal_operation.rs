use std::borrow::Cow;
use thiserror::Error;

/// Indicates that the user has performed an operation that was not legal in the application's
/// current state.
#[derive(Clone, Debug, Error, PartialEq)]
#[error("the user has performed an operation that is not legal in the current state: {operation}")]
pub struct IllegalOperation {
    // Boxed so that `IonError` stays 16 bytes.
    operation: Box<Cow<'static, str>>,
}

impl IllegalOperation {
    pub(crate) fn new(description: impl Into<Cow<'static, str>>) -> Self {
        IllegalOperation {
            operation: Box::new(description.into()),
        }
    }

    pub fn operation(&self) -> &str {
        &self.operation
    }
}
