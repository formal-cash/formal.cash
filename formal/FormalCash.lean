import FormalCash.HashCall
import FormalCash.Spec.ZcashV7
import FormalCash.Spec.Policy
import FormalCash.Model.ConsignmentDAG
import FormalCash.PCD.Settlement
import FormalCash.PCD.Header
import FormalCash.PCD.Qualification
import FormalCash.PCD.CanonicalReplay
import FormalCash.PCD.AuthenticatedReplay
import FormalCash.PCD.Backend.Fri
import FormalCash.PCD.Backend.FriRecursive
import FormalCash.PCD.Backend.FriMmcs
import FormalCash.PCD.Backend.FriQueryGeometry
import FormalCash.PCD.Backend.FriTraceWindow
import FormalCash.PCD.Backend.FriTraceStatement
import FormalCash.PCD.Backend.FriChildOpeningWitness
import FormalCash.PCD.Backend.FriActionReadout
import FormalCash.PCD.Backend.FriPortableImport
import FormalCash.PCD.Backend.FriActionWiring
import FormalCash.PCD.Backend.FriPayImport
import FormalCash.PCD.Backend.FriPayTrace
import FormalCash.PCD.Backend.FriLookupBudget
import FormalCash.PCD.Backend.FriBatchStages
import FormalCash.PCD.Backend.FriPrunedPath
import FormalCash.PCD.Backend.FriPayQualification
import FormalCash.PCD.Backend.FriRustBatchReader
import FormalCash.PCD.Backend.FriPayChildExecution
import FormalCash.PCD.Backend.FriPreprocessing
import FormalCash.PCD.Backend.FriSettlementWitness
import FormalCash.PCD.Backend.FriFold
import FormalCash.PCD.Backend.FriLookupPolynomial
import FormalCash.PCD.Backend.FriLookupBounds
import FormalCash.PCD.Backend.FriLogUpRows
import FormalCash.PCD.Backend.FriQuotient
import FormalCash.PCD.Backend.FriAuthorization
import FormalCash.PCD.Backend.FriPoseidon
import FormalCash.PCD.Backend.FriPoseidonRounds
import FormalCash.PCD.Backend.FriRecompose
import FormalCash.PCD.Backend.FriLocalStep
import FormalCash.PCD.Backend.FriStatement
import FormalCash.PCD.Backend.FriSettlement
import FormalCash.Proofs.PolicySafety
import FormalCash.Proofs.MintCap
import FormalCash.Proofs.DAGSoundness
import FormalCash.AirBridge.KoalaPrime
import FormalCash.AirBridge.KoalaField
import FormalCash.AirBridge.ExportedSpecs
import FormalCash.AirBridge.PrimeTranslation
import FormalCash.AirBridge.Refinement
import FormalCash.AirBridge.BoundaryEquiv

namespace FormalCash

/-- Phase 0 smoke theorem retained for backwards compatibility. -/
theorem phase0_smoke : True := trivial

end FormalCash
