use fc_boundary::pcd::{BackendId, CodecError, Context, ProofProfile};

use super::header::Header;
use super::step::Step;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement {
    step: u16,
    header: u16,
    context: Context,
    profile: ProofProfile,
    layer: Option<u16>,
    claim: Vec<u8>,
}

impl Statement {
    /// Backend inputs must bind these bytes along with the registered application relation.
    pub fn encode(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        bytes.extend(b"FCS1");
        bytes.push(1); // Spendable proof context, including its internal stages.
        bytes.push(self.profile.backend as u8);
        bytes.extend(self.profile.profile_id);
        bytes.push(u8::from(self.layer.is_some()));
        bytes.extend(self.layer.unwrap_or_default().to_le_bytes());
        bytes.extend(self.step.to_le_bytes());
        bytes.extend(self.header.to_le_bytes());
        bytes.push(self.context.network as u8);
        bytes.extend(self.context.genesis);
        bytes.extend(self.context.asset);
        bytes.extend(&self.claim);
        bytes
    }

    pub fn claim(&self) -> &[u8] {
        &self.claim
    }

    pub fn backend(&self) -> BackendId {
        self.profile.backend
    }
}

pub struct ApprovedRegistry {
    pub context: Context,
    pub profile: ProofProfile,
    pub steps: Vec<super::step::StepId>,
}

impl ApprovedRegistry {
    pub fn statement<S: Step>(
        &self,
        opening: &<S::Output as Header>::Opening,
        layer: Option<u16>,
    ) -> Result<Statement, CodecError> {
        if !self.steps.contains(&S::ID) {
            return Err(CodecError::Context);
        }
        match (self.profile.max_layer, layer) {
            (None, None) => (),
            (Some(max), Some(level)) if level <= max => (),
            _ => return Err(CodecError::Context),
        }
        Ok(Statement {
            step: S::ID as u16,
            header: S::Output::TAG,
            context: self.context,
            profile: self.profile,
            layer,
            claim: S::Output::encode(self.context, opening)?,
        })
    }
}
