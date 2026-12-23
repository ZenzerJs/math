import B51ThreeCommon5443D43517Physical
set_option autoImplicit false
set_option maxRecDepth 120000
set_option maxHeartbeats 12000000
namespace B51ThreeCommon
open B51Zero B51ThreeLoose

def common5443CountCodes (k : Nat) : List Nat :=
  (List.range 128).filter (fun m=> (List.range 7).countP m.testBit == k)
def common5443Codes4 : List Nat := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120]
def common5443Codes2 : List Nat := [3,5,6,9,10,12,17,18,20,24,33,34,36,40,48,65,66,68,72,80,96]
theorem common5443Codes4_eq : common5443Codes4=common5443CountCodes 4 := by decide +kernel
theorem common5443Codes2_eq : common5443Codes2=common5443CountCodes 2 := by decide +kernel

def common5443Admitted (s f g : Nat) : Bool :=
  (List.range 10).all (fun i=>decide
    (([s,f,g] : List Nat).countP (fun m=>m.testBit i)≤commonTriples.countP (fun m=>m.testBit i)))

def common5443Orbits : List (List Nat) :=
  c5443Hue.map Prod.fst ++ d15Hue.map Prod.fst ++ d15ReverseHue ++
  d33Hue.map Prod.fst ++ d33ReverseHue ++ d65Hue.map Prod.fst ++
  d80Hue.map Prod.fst ++ d80ReverseCanonical ++ d43Hue.map Prod.fst ++
  d43ReverseCanonical ++ d46Hue.map Prod.fst ++ d17Hue.map Prod.fst

def common5443Scan (s : Nat) : Bool := common5443Codes2.all (fun f=>common5443Codes2.all
  (fun g=> !common5443Admitted s f g || common5443Orbits.contains [s,f,g]))

theorem common5443Orbits_card : common5443Orbits.length=270 := by decide +kernel
#print axioms common5443Orbits_card
end B51ThreeCommon
