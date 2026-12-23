import B51Four456OrbitCore
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
namespace ShanRankNineArithmetic.B51Geometry.FourSix.OrbitFive
def word : List Nat := [3,3,2,2,2,2,1,0,0,0]
def canon : List Nat := [13,22,42,49,67]
def table : OrbitTable := [([13,22,42,49,67],[0,1,2,3,4,5,6,7,8,9]),([13,26,38,49,67],[0,1,2,3,5,4,6,7,8,9]),([14,21,41,50,67],[0,1,2,4,3,5,6,7,8,9]),([14,25,37,50,67],[0,1,2,4,5,3,6,7,8,9]),([21,26,38,41,67],[0,1,2,5,3,4,6,7,8,9]),([22,25,37,42,67],[0,1,2,5,4,3,6,7,8,9])]
theorem valid : table.all (witnessOK canon)=true := by decide +kernel
theorem covered : audit 5 word table=true := by decide +kernel
theorem physical_orbit {L : List Nat} (h : MaskSystem 5 word L) :
    ∃ P : List Nat, P.Perm (List.range 10) ∧ (L.map (move P)).Perm canon :=
  verified_orbit h covered valid
#print axioms physical_orbit
end ShanRankNineArithmetic.B51Geometry.FourSix.OrbitFive
