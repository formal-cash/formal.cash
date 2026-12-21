import FormalCash.PCD.Qualification

open FormalCash.PCD.Qualification

private def traceLine (event : Event) : String :=
  let inputs := String.intercalate "," (event.inputs.map fun (ordinal, slot) => s!"{ordinal}:{slot}")
  let outputs := String.intercalate "," (event.amounts.map toString)
  s!"event_trace={event.ordinal} inputs={inputs} outputs={outputs}"

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a Rust qualification replay file")
  let text ← IO.FS.readFile path
  let observed := (text.splitOn "\n").filter (·.startsWith "event_trace=")
  let expected := qualificationEvents.map traceLine
  unless observed == expected do
    throw (IO.userError "Rust qualification events differ from the Lean schedule")
  IO.println s!"[pcd-qualification] {observed.length} Rust replay events match the checked Lean schedule."
