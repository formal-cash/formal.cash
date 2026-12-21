/- Executable KoalaBear Poseidon2 reference for shared settlement vectors.
The round constants are the width-16 parameters used by fc-air. -/
import FormalCash.HashCall

namespace FormalCash.PCD
def poseidon2InitialRounds : Array (Array UInt64) := #[
  #[2128964168, 288780357, 316938561, 2126233899, 426817493, 1714118888, 1045008582, 1738510837, 889721787, 8866516, 681576474, 419059826, 1596305521, 1583176088, 1584387047, 1529751136],
  #[1863858111, 1072044075, 517831365, 1464274176, 1138001621, 428001039, 245709561, 1641420379, 1365482496, 770454828, 693167409, 757905735, 136670447, 436275702, 525466355, 1559174242],
  #[1030087950, 869864998, 322787870, 267688717, 948964561, 740478015, 679816114, 113662466, 2066544572, 1744924186, 367094720, 1380455578, 1842483872, 416711434, 1342291586, 1692058446],
  #[1493348999, 1113949088, 210900530, 1071655077, 610242121, 1136339326, 2020858841, 1019840479, 678147278, 1678413261, 1361743414, 61132629, 1209546658, 64412292, 1936878279, 1980661727]
]
def poseidon2FinalRounds : Array (Array UInt64) := #[
  #[1139268644, 630873441, 669538875, 462500858, 876500520, 1214043330, 383937013, 375087302, 636912601, 307200505, 390279673, 1999916485, 1518476730, 1606686591, 1410677749, 1581191572],
  #[1004269969, 143426723, 1747283099, 1016118214, 1749423722, 66331533, 1177761275, 1581069649, 1851371119, 852520128, 1499632627, 1820847538, 150757557, 884787840, 619710451, 1651711087],
  #[505263814, 212076987, 1482432120, 1458130652, 382871348, 417404007, 2066495280, 1996518884, 902934924, 582892981, 1337064375, 1199354861, 2102596038, 1533193853, 1436311464, 2012303432],
  #[839997195, 1225781098, 2011967775, 575084315, 1309329169, 786393545, 995788880, 1702925345, 1444525226, 908073383, 1811535085, 1531002367, 1635653662, 1585100155, 867006515, 879151050]
]
def poseidon2InternalRounds : Array UInt64 := #[1423960925, 2101391318, 1915532054, 275400051, 1168624859, 1141248885, 356546469, 1165250474, 1320543726, 932505663, 1204226364, 1452576828, 1774936729, 926808140, 1184948056, 1186493834, 843181003, 185193011, 452207447, 510054082]
private def diagonal : Array UInt64 := #[2130706431, 1, 2, 1065353217, 3, 4, 1065353216, 2130706430, 2130706429, 2122383361, 1864368129, 2130706306, 8323072, 266338304, 133169152, 127]

private def modulus : UInt64 := 2130706433
private def cube (x : UInt64) : UInt64 := (x * x % modulus) * x % modulus

private def mds (state : Array UInt64) : Array UInt64 := Id.run do
  let mut next := state
  for j in [:4] do
    let i := 4 * j
    let a := state[i]!
    let b := state[i + 1]!
    let c := state[i + 2]!
    let d := state[i + 3]!
    next := next.set! i ((2*a + 3*b + c + d) % modulus)
    next := next.set! (i+1) ((a + 2*b + 3*c + d) % modulus)
    next := next.set! (i+2) ((a + b + 2*c + 3*d) % modulus)
    next := next.set! (i+3) ((3*a + b + c + 2*d) % modulus)
  return (List.range 16).toArray.map fun i =>
    let j := i % 4
    (next[i]! + next[j]! + next[j+4]! + next[j+8]! + next[j+12]!) % modulus

private def externalRound (state rc : Array UInt64) : Array UInt64 :=
  mds ((List.range 16).toArray.map fun i => cube ((state[i]! + rc[i]!) % modulus))

private def internalRound (state : Array UInt64) (rc : UInt64) : Array UInt64 :=
  let state := state.set! 0 (cube ((state[0]! + rc) % modulus))
  let sum := state.foldl (· + ·) 0
  (List.range 16).toArray.map fun i => (sum + state[i]! * diagonal[i]!) % modulus

private def permute (state : Array UInt64) : Array UInt64 :=
  let state := poseidon2InitialRounds.foldl externalRound (mds state)
  let state := poseidon2InternalRounds.foldl internalRound state
  poseidon2FinalRounds.foldl externalRound state

abbrev Digest := Array UInt64

def u32Words (value : Nat) : List UInt64 :=
  [UInt64.ofNat (value % 65536), UInt64.ofNat (value / 65536)]

private def packedBytes : List UInt8 → List UInt64
  | [] => []
  | [a] => [UInt64.ofNat a.toNat]
  | a :: b :: tail => UInt64.ofNat (a.toNat + 256 * b.toNat) :: packedBytes tail

def hashWords (domain : UInt64) (words : List UInt64) : Digest := Id.run do
  let input := (domain :: UInt64.ofNat words.length :: words).toArray
  let mut state := Array.replicate 16 0
  for i in [:(input.size + 7) / 8] do
    for j in [:8] do
      state := state.set! j (input[8*i + j]?.getD 0)
    state := permute state
  return state.extract 0 8

def hashBytes (domain : UInt64) (bytes : List UInt8) : Digest :=
  hashWords domain (u32Words bytes.length ++ packedBytes bytes)

def digestBytes (digest : Digest) : List UInt8 :=
  digest.toList.flatMap fun v => FormalCash.u32LeBytes (UInt32.ofNat v.toNat)

end FormalCash.PCD
