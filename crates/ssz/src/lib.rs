#![cfg_attr(not(feature = "std"), no_std)]

#[cfg(feature = "alloc")]
extern crate alloc;

mod decode;
mod encode;
mod error;

#[cfg(feature = "ethereum_types")]
mod ethereum_types;

// The code `ssz-derive` generates refers to this library as `libssz::`.
#[cfg(feature = "verif-example")]
extern crate self as libssz;

#[cfg(feature = "verif-example")]
pub mod verif_example;

pub use decode::{decode_list_with_max, decode_vector, ContainerDecoder, SszDecode};
pub use encode::{ContainerEncoder, SszEncode};
pub use error::DecodeError;

pub const BYTES_PER_LENGTH_OFFSET: usize = 4;
pub const BYTES_PER_CHUNK: usize = 32;
