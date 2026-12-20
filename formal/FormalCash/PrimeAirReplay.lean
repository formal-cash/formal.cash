/-
  FormalCash/PrimeAirReplay.lean

  Standalone executable (`lake exe prime_air_replay`, isolated from `FormalCash.lean`
  since it uses `import Lean.Data.Json`) that:
  1. Parses `fixtures/air_specs/{transfer,mint,policy,fold}_air.json` and
     `fixtures/air_specs/witness_samples.json`.
  2. Verifies JSON AIR dimensions against `FormalCash.AirBridge.allAirSpecs`.
  3. Lifts all 4 AIR `IrOp` DAGs via `PrimeTranslation.translateOps`.
  4. Evaluates every lifted `PrimeExpr` constraint root via `evalPrimeExpr` on all
     honest witness sample rows (row 0, active Poseidon2 transition, padding row),
     asserting 0 residual on every root, AND non-zero residual on mutated rows.
-/

import Lean.Data.Json
import FormalCash.AirBridge.PrimeTranslation

namespace FormalCash.PrimeAirReplay

open Lean
open FormalCash.AirBridge

structure ExportedProgram where
  version : Nat
  fieldPrime : Nat
  name : String
  height : Nat
  width : Nat
  fixedWidth : Nat
  publicWidth : Nat
  maxDegree : Nat
  constraints : Nat
  roots : Array Nat
  constraintNames : Array String
  ops : Array (Array Nat)
  deriving FromJson

structure SampleRow where
  rowIndex : Nat
  mainLocal : Array Nat
  mainNext : Array Nat
  prepLocal : Array Nat
  prepNext : Array Nat
  isFirst : Bool
  isLast : Bool
  isTransition : Bool
  deriving FromJson, Inhabited

structure AirSample where
  name : String
  publicValues : Array Nat
  rows : Array SampleRow
  deriving FromJson

structure WitnessSamplesFile where
  version : Nat
  samples : Array AirSample
  deriving FromJson

private def readJson [FromJson α] (path : System.FilePath) : IO α := do
  let content ← IO.FS.readFile path
  match (Json.parse content).bind fromJson? with
  | .ok a => pure a
  | .error msg => throw <| IO.userError s!"Failed parsing {path}: {msg}"

private def ensure (cond : Bool) (msg : String) : IO Unit := do
  unless cond do
    throw <| IO.userError msg

private def decodeTriple? (tri : Array Nat) : Option IrOp :=
  if tri.size != 3 then
    none
  else
    let tag := tri[0]!
    let a := tri[1]!
    let b := tri[2]!
    match tag with
    | 0 => if b == 0 then some (.const a) else none
    | 1 => if b == 0 then some (.mainLocal a) else none
    | 2 => if b == 0 then some (.mainNext a) else none
    | 3 => if b == 0 then some (.prepLocal a) else none
    | 4 => if b == 0 then some (.prepNext a) else none
    | 5 => if b == 0 then some (.publicVal a) else none
    | 6 =>
      if b != 0 then none
      else match a with
        | 0 => some (.flag .firstRow)
        | 1 => some (.flag .lastRow)
        | 2 => some (.flag .transition)
        | _ => none
    | 7 => some (.add a b)
    | 8 => some (.sub a b)
    | 9 => some (.mul a b)
    | 10 => if b == 0 then some (.neg a) else none
    | _ => none

private def mkEnv (pubVals : Array Nat) (row : SampleRow) : IrRowEnv :=
  { mainLocal := fun c => row.mainLocal[c]?.getD 0
    mainNext := fun c => row.mainNext[c]?.getD 0
    prepLocal := fun c => row.prepLocal[c]?.getD 0
    prepNext := fun c => row.prepNext[c]?.getD 0
    publicVal := fun i => pubVals[i]?.getD 0
    isFirst := row.isFirst
    isLast := row.isLast
    isTransition := row.isTransition }

private def replayOneAir (fixturesDir : System.FilePath) (filename : String)
    (metaSpec : AirMetadata) (samplesFile : WitnessSamplesFile) : IO Unit := do
  let prog : ExportedProgram ← readJson (fixturesDir / filename)
  ensure (prog.version == 1) s!"{prog.name}: unexpected version {prog.version}"
  ensure (prog.name == metaSpec.name) s!"name mismatch {prog.name} != {metaSpec.name}"
  ensure (prog.fieldPrime == metaSpec.fieldPrime) s!"{prog.name}: prime mismatch"
  ensure (prog.height == metaSpec.height) s!"{prog.name}: height mismatch"
  ensure (prog.width == metaSpec.mainCols) s!"{prog.name}: mainCols mismatch"
  ensure (prog.fixedWidth == metaSpec.prepCols) s!"{prog.name}: prepCols mismatch"
  ensure (prog.publicWidth == metaSpec.publicWidth) s!"{prog.name}: publicWidth mismatch"
  ensure (prog.maxDegree == metaSpec.maxDegree) s!"{prog.name}: maxDegree mismatch"
  ensure (prog.constraints == metaSpec.constraintCount) s!"{prog.name}: constraintCount mismatch"
  ensure (prog.roots.size == prog.constraints) s!"{prog.name}: roots size mismatch"
  ensure (prog.ops.size == metaSpec.irOpCount) s!"{prog.name}: irOpCount mismatch"

  let some irOps := prog.ops.toList.mapM decodeTriple?
    | throw <| IO.userError s!"{prog.name}: invalid IrOp triple in exported JSON"

  let some exprs := translateOps irOps prog.roots.toList
    | throw <| IO.userError s!"{prog.name}: PrimeTranslation.translateOps returned none"

  ensure (exprs.length == prog.constraints) s!"{prog.name}: translated expression count mismatch"

  let some sample := samplesFile.samples.find? (fun s => s.name == prog.name)
    | throw <| IO.userError s!"Missing witness sample for {prog.name}"

  ensure (sample.publicValues.size == prog.publicWidth)
    s!"{prog.name}: sample publicValues length mismatch"
  ensure (sample.rows.size == 3) s!"{prog.name}: expected 3 sample rows"

  let exprArr := exprs.toArray
  for row in sample.rows do
    ensure (row.mainLocal.size == prog.width) s!"{prog.name} row {row.rowIndex}: mainLocal width mismatch"
    ensure (row.mainNext.size == prog.width) s!"{prog.name} row {row.rowIndex}: mainNext width mismatch"
    ensure (row.prepLocal.size == prog.fixedWidth) s!"{prog.name} row {row.rowIndex}: prepLocal width mismatch"
    ensure (row.prepNext.size == prog.fixedWidth) s!"{prog.name} row {row.rowIndex}: prepNext width mismatch"

    let env := mkEnv sample.publicValues row
    for idx in [:exprArr.size] do
      let val := evalPrimeExpr env exprArr[idx]!
      if val != 0 then
        let cname := prog.constraintNames[idx]?.getD "<unknown>"
        throw <| IO.userError
          s!"{prog.name} row {row.rowIndex}: constraint #{idx} ({cname}) evaluated to {val} != 0"

  -- Negative check: mutate row 0 mainLocal[0] and verify at least one constraint fails (!= 0).
  let row0 := sample.rows[0]!
  let badVal0 := (row0.mainLocal[0]! + 1) % KOALABEAR_P
  let badRow0 : SampleRow := { row0 with mainLocal := row0.mainLocal.set! 0 badVal0 }
  let badEnv0 := mkEnv sample.publicValues badRow0
  let rejected0 := exprArr.any (fun e => evalPrimeExpr badEnv0 e != 0)
  ensure rejected0 s!"{prog.name}: mutated row 0 unexpectedly satisfied all PrimeExpr constraints"

  -- Negative check: mutate padding row mainLocal[0] to 1 and verify pad_zero catches it.
  let padRow := sample.rows[2]!
  let badPad : SampleRow := { padRow with mainLocal := padRow.mainLocal.set! 0 1 }
  let badPadEnv := mkEnv sample.publicValues badPad
  let rejectedPad := exprArr.any (fun e => evalPrimeExpr badPadEnv e != 0)
  ensure rejectedPad s!"{prog.name}: mutated padding row unexpectedly satisfied all PrimeExpr constraints"

  IO.println s!"[prime_air_replay] {prog.name}: ops={irOps.length}, roots={exprArr.size}, honest_rows={sample.rows.size} (all 0), mutated_row0=rejected, mutated_pad=rejected"

def runReplay (fixturesDir : System.FilePath) : IO Unit := do
  let samplesFile : WitnessSamplesFile ← readJson (fixturesDir / "witness_samples.json")
  ensure (samplesFile.version == 1) s!"Unexpected witness_samples.json version {samplesFile.version}"
  let targets : List (String × AirMetadata) :=
    [ ("transfer_air.json", transferAirSpec)
    , ("mint_air.json", mintAirSpec)
    , ("policy_air.json", policyAirSpec)
    , ("fold_air.json", foldAirSpec)
    ]
  for (fname, spec) in targets do
    replayOneAir fixturesDir fname spec samplesFile
  IO.println "[prime_air_replay] PASS: all 4 AIRs translated via PrimeTranslation.translateOps and replayed cleanly."

end FormalCash.PrimeAirReplay

def main (args : List String) : IO Unit := do
  let defaultDir : System.FilePath ← do
    let relFromFormal : System.FilePath := ⟨"../fixtures/air_specs"⟩
    if ← relFromFormal.pathExists then pure relFromFormal
    else pure ⟨"fixtures/air_specs"⟩
  let fixturesDir : System.FilePath := match args with
    | p :: _ => ⟨p⟩
    | [] => defaultDir
  FormalCash.PrimeAirReplay.runReplay fixturesDir
