import ShanDenseFanoMinusOrbitSmallChecks
import ShanDenseFanoMinusOrbitCoverer
import ShanDenseFanoMinusOrbit2421Part0
import ShanDenseFanoMinusOrbit2421Part1
import ShanDenseFanoMinusOrbit2422Part0
import ShanDenseFanoMinusOrbit2422Part1
import ShanDenseFanoMinusOrbit2422Part2
import ShanDenseFanoMinusOrbit2423Part0
import ShanDenseFanoMinusOrbit2423Part1
import ShanDenseFanoMinusOrbit2423Part2
import ShanDenseFanoMinusOrbit2423Part3

namespace ShanDenseSemantics.FanoMinus
open ShanDenseSearch
def depthD_2421 (i : Nat) : Nat := ([3,2] : List Nat)[i]?.getD 0
theorem closedOrbitD_2421 : orbitSix 24 2 1 = false := by
  apply orbitSix_from_fronts depthD_2421
  intro i hi
  have hL : (reps6 2 1).length = 2 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact closeD_2421_0
  · exact closeD_2421_1
#print axioms closedOrbitD_2421

def depthD_2422 (i : Nat) : Nat := ([4,2,4] : List Nat)[i]?.getD 0
theorem closedOrbitD_2422 : orbitSix 24 2 2 = false := by
  apply orbitSix_from_fronts depthD_2422
  intro i hi
  have hL : (reps6 2 2).length = 3 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases h with rfl | rfl | rfl
  · exact closeD_2422_0
  · exact closeD_2422_1
  · exact closeD_2422_2
#print axioms closedOrbitD_2422

def depthD_2423 (i : Nat) : Nat := ([4,3,4,0] : List Nat)[i]?.getD 0
theorem closedOrbitD_2423 : orbitSix 24 2 3 = false := by
  apply orbitSix_from_fronts depthD_2423
  intro i hi
  have hL : (reps6 2 3).length = 4 := by decide +kernel
  rw [hL] at hi
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact closeD_2423_0
  · exact closeD_2423_1
  · exact closeD_2423_2
  · exact closeD_2423_3
#print axioms closedOrbitD_2423

theorem allSixOrbitRowsChecked : OrbitSixRowsChecked := by
  intro t ht
  simp only [sixRowsToCheck,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact closedOrbitD_2421
  · exact closedOrbitD_2422
  · exact closedOrbitD_2423
  · exact closedOrbit_2433
  · exact closedOrbit_2522
  · exact closedOrbit_2523


theorem no_six_residue_if_le_six {H : List Mask} {a b : Mask}
    (hm : H.length=24 ∨ H.length=25)
    (htr : ∀ t ∈ H, triple t) (hl : Linear H) (hN : H.Nodup) (hno : ¬HasFour H)
    (hdeg : MinDegree H) (hcap : RemainderBound 6 H) (ha : a ∈ H) (hb : b ∈ H) (hab : disjoint a b) :
    (residue H a b).length ≠ 6 :=
  no_six_if_orbitrows orbitCoverCertified allSixOrbitRowsChecked hm htr hl hN hno hcap hdeg ha hb hab
#print axioms allSixOrbitRowsChecked
#print axioms no_six_residue_if_le_six
end ShanDenseSemantics.FanoMinus
