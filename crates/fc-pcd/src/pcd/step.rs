use fc_boundary::pcd::NoteClaim;
use fc_csv::{Transition, WitnessAnchor};

use super::application::{Delivery, Genesis};
use super::header::{Header, NoteHeader, PairHeader, UnitHeader};
use super::settlement::SettlementWitness;

pub trait Step: sealed::Sealed {
    type Left: Header;
    type Right: Header;
    type Output: Header;
    type Witness;
    const ID: StepId;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u16)]
pub enum StepId {
    Mint = 1,
    Pay = 2,
    SplitLeft = 3,
    SplitRight = 4,
    FusePair = 5,
    Merge = 6,
}

pub struct MintWitness {
    pub genesis: Genesis,
    pub issued: Delivery,
    pub settlement: SettlementWitness,
    pub anchor: WitnessAnchor,
}

pub struct TransferWitness {
    pub transition: Transition,
    pub settlement: SettlementWitness,
    pub anchor: WitnessAnchor,
    pub deliveries: Vec<Delivery>,
}

pub enum Mint {}
pub enum Pay {}
pub enum SplitLeft {}
pub enum SplitRight {}
pub enum FusePair {}
pub enum Merge {}

impl Step for Mint {
    type Left = UnitHeader;
    type Right = UnitHeader;
    type Output = NoteHeader;
    type Witness = MintWitness;
    const ID: StepId = StepId::Mint;
}

impl Step for Pay {
    type Left = NoteHeader;
    type Right = UnitHeader;
    type Output = NoteHeader;
    type Witness = TransferWitness;
    const ID: StepId = StepId::Pay;
}

impl Step for SplitLeft {
    type Left = NoteHeader;
    type Right = UnitHeader;
    type Output = NoteHeader;
    type Witness = TransferWitness;
    const ID: StepId = StepId::SplitLeft;
}

impl Step for SplitRight {
    type Left = NoteHeader;
    type Right = UnitHeader;
    type Output = NoteHeader;
    type Witness = TransferWitness;
    const ID: StepId = StepId::SplitRight;
}

impl Step for FusePair {
    type Left = NoteHeader;
    type Right = NoteHeader;
    type Output = PairHeader;
    type Witness = [NoteClaim; 2];
    const ID: StepId = StepId::FusePair;
}

impl Step for Merge {
    type Left = PairHeader;
    type Right = UnitHeader;
    type Output = NoteHeader;
    type Witness = TransferWitness;
    const ID: StepId = StepId::Merge;
}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::Mint {}
    impl Sealed for super::Pay {}
    impl Sealed for super::SplitLeft {}
    impl Sealed for super::SplitRight {}
    impl Sealed for super::FusePair {}
    impl Sealed for super::Merge {}
}
