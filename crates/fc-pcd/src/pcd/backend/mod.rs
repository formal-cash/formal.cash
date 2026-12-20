#[cfg(feature = "pcd-fri")]
pub mod fri;

use fc_boundary::pcd::{BackendId, ProofProfile};

use super::registry::Statement;
use super::step::{MintWitness, Step};

pub(crate) mod sealed {
    pub trait Sealed {}
}

pub struct Parent<'a, C> {
    pub statement: &'a Statement,
    pub continuation: &'a C,
}

pub enum Parents<'a, C> {
    Unary(Parent<'a, C>),
    Binary([Parent<'a, C>; 2]),
}

pub trait PcdBackend: sealed::Sealed {
    type Continuation;
    type Error;
    const ID: BackendId;

    fn profile(&self) -> &ProofProfile;
    fn prove_seed(
        &self,
        expected: &Statement,
        mint: &MintWitness,
    ) -> Result<Self::Continuation, Self::Error>;
    fn compose<S: Step>(
        &self,
        parents: Parents<'_, Self::Continuation>,
        witness: &S::Witness,
        expected: &Statement,
    ) -> Result<Self::Continuation, Self::Error>;
    fn verify(&self, expected: &Statement, proof: &Self::Continuation) -> Result<(), Self::Error>;
    fn encode(&self, proof: &Self::Continuation) -> Result<Vec<u8>, Self::Error>;
    fn decode(&self, bytes: &[u8]) -> Result<Self::Continuation, Self::Error>;
}
