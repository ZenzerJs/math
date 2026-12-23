import M2424CutLeaf16
import M2424CutLeaf17
import M2424CutLeaf18
import M2424CutLeaf19
import M2424CutLeaf20
import M2424CutLeaf21
import M2424CutLeaf22
import M2424CutLeaf23
import M2424CutLeaf24
import M2424CutLeaf25
import M2424CutLeaf26
import M2424CutLeaf27
import M2424CutLeaf28
import M2424CutLeaf29
import M2424CutLeaf30
import M2424CutLeaf31
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range16 (i : Nat) (hl : 16 ≤ i) (hu : i < 32) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf16 hW
  · exact leaf17 hW
  · exact leaf18 hW
  · exact leaf19 hW
  · exact leaf20 hW
  · exact leaf21 hW
  · exact leaf22 hW
  · exact leaf23 hW
  · exact leaf24 hW
  · exact leaf25 hW
  · exact leaf26 hW
  · exact leaf27 hW
  · exact leaf28 hW
  · exact leaf29 hW
  · exact leaf30 hW
  · exact leaf31 hW
#print axioms range16
end ShanDenseSemantics.FanoMinus.M2424Census
