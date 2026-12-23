import B51Four456OrbitCore
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
namespace ShanRankNineArithmetic.B51Geometry.FourSix.OrbitFourOne
def word : List Nat := [3,2,2,2,1,1,1,0,0,0]
def canon : List Nat := [14,19,37,73]
def table : OrbitTable := [([14,19,37,73],[0,1,2,3,4,5,6,7,8,9]),([14,19,41,69],[0,1,2,3,4,6,5,7,8,9]),([14,21,35,73],[0,1,2,3,5,4,6,7,8,9]),([14,21,41,67],[0,1,2,3,5,6,4,7,8,9]),([14,25,35,69],[0,1,2,3,6,4,5,7,8,9]),([14,25,37,67],[0,1,2,3,6,5,4,7,8,9])]
theorem valid : table.all (witnessOK canon)=true := by decide +kernel
theorem covered : audit 4 word table=true := by decide +kernel
theorem physical_orbit {L : List Nat} (h : MaskSystem 4 word L) :
    ∃ P : List Nat, P.Perm (List.range 10) ∧ (L.map (move P)).Perm canon :=
  verified_orbit h covered valid
#print axioms physical_orbit
end ShanRankNineArithmetic.B51Geometry.FourSix.OrbitFourOne
