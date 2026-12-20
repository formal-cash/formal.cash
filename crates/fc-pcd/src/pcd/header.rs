use fc_boundary::pcd::{CodecError, Context, NoteClaim, PairClaim};

use super::application::Delivery;

pub trait Header: sealed::Sealed {
    type Opening;
    const TAG: u16;
    fn encode(context: Context, opening: &Self::Opening) -> Result<Vec<u8>, CodecError>;
}

pub enum UnitHeader {}
pub enum NoteHeader {}
pub enum PairHeader {}

impl Header for UnitHeader {
    type Opening = ();
    const TAG: u16 = 0;

    fn encode(_: Context, _: &()) -> Result<Vec<u8>, CodecError> {
        Ok(Vec::new())
    }
}

impl Header for NoteHeader {
    type Opening = (NoteClaim, Delivery);
    const TAG: u16 = 1;

    fn encode(context: Context, (claim, delivery): &Self::Opening) -> Result<Vec<u8>, CodecError> {
        if claim.context != context || !delivery.matches(claim) {
            return Err(CodecError::Context);
        }
        Ok(claim.encode()?.to_vec())
    }
}

impl Header for PairHeader {
    type Opening = [NoteClaim; 2];
    const TAG: u16 = 2;

    fn encode(context: Context, opening: &Self::Opening) -> Result<Vec<u8>, CodecError> {
        if opening[0].context != context {
            return Err(CodecError::Context);
        }
        PairClaim::new(*opening)?.encode()
    }
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::UnitHeader {}
    impl Sealed for super::NoteHeader {}
    impl Sealed for super::PairHeader {}
}
