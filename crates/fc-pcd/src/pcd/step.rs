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

/// Derive the V2 output step from the application action and selected slot.
/// Pair construction is a separate internal statement.
pub fn native_step(action: super::application::Action, slot: u8) -> Option<StepId> {
    use super::application::Action;
    match (action, slot) {
        (Action::Mint, 0) => Some(StepId::Mint),
        (Action::Pay, 0) => Some(StepId::Pay),
        (Action::Split, 0) => Some(StepId::SplitLeft),
        (Action::Split, 1) => Some(StepId::SplitRight),
        (Action::Merge, 0) => Some(StepId::Merge),
        _ => None,
    }
}

/// Host-side V2 public inputs. Parent claims precede projected outputs.
/// A future circuit must constrain the same layout and the transition itself.
#[derive(Clone, Copy)]
pub enum NativeEncoding {
    Full,
    Digest,
}

impl NativeEncoding {
    pub const fn width(self) -> usize {
        match self {
            Self::Full => fc_boundary::pcd::v2::NoteClaim::WORDS,
            Self::Digest => 8,
        }
    }

    pub fn words(
        self,
        ctx: fc_boundary::pcd::Context,
        action: super::application::Action,
        parents: &[fc_boundary::pcd::v2::NoteClaim],
        outputs: &[fc_boundary::pcd::v2::NoteClaim],
    ) -> Result<Vec<u32>, fc_boundary::pcd::CodecError> {
        use fc_boundary::pcd::{v2::PairClaim, CodecError};
        if action.arity() != (parents.len(), outputs.len()) {
            return Err(CodecError::Length);
        }
        if let [left, right] = parents {
            PairClaim::new([*left, *right])?;
        }
        for (slot, c) in outputs.iter().enumerate() {
            if c.output.output_index as usize != slot
                || c.output.event_id != outputs[0].output.event_id
                || c.lineage != outputs[0].lineage
                || c.height != outputs[0].height
                || c.tx_position != outputs[0].tx_position
            {
                return Err(CodecError::Value);
            }
        }
        let mut words = Vec::with_capacity((parents.len() + outputs.len()) * self.width());
        for c in parents.iter().chain(outputs) {
            if c.context != ctx {
                return Err(CodecError::Context);
            }
            match self {
                Self::Full => words.extend(c.words()?.map(u32::from)),
                Self::Digest => words.extend(super::native::claim_root(c)?.limbs),
            }
        }
        Ok(words)
    }
}
