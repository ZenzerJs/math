import B51Four456OrbitCore
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 9000000
namespace ShanRankNineArithmetic.B51Geometry.FourSix.OrbitSix
def word : List Nat := [3,3,3,3,2,2,2,0,0,0]
def canon : List Nat := [19,28,37,42,70,73]
def table : OrbitTable := [([19,28,37,42,70,73],[0,1,2,3,4,5,6,7,8,9]),([19,28,38,41,69,74],[0,1,2,3,4,6,5,7,8,9]),([21,26,35,44,70,73],[0,1,2,3,5,4,6,7,8,9]),([21,26,38,41,67,76],[0,1,2,3,5,6,4,7,8,9]),([22,25,35,44,69,74],[0,1,2,3,6,4,5,7,8,9]),([22,25,37,42,67,76],[0,1,2,3,6,5,4,7,8,9])]
theorem valid : table.all (witnessOK canon)=true := by decide +kernel
theorem covered : audit 6 word table=true := by decide +kernel
theorem physical_orbit {L : List Nat} (h : MaskSystem 6 word L) :
    ∃ P : List Nat, P.Perm (List.range 10) ∧ (L.map (move P)).Perm canon :=
  verified_orbit h covered valid
#print axioms physical_orbit
end ShanRankNineArithmetic.B51Geometry.FourSix.OrbitSix
