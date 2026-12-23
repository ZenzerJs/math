import M2434CutLeaf96
import M2434CutLeaf97
import M2434CutLeaf98
import M2434CutLeaf99
import M2434CutLeaf100
import M2434CutLeaf101
import M2434CutLeaf102
import M2434CutLeaf103
import M2434CutLeaf104
import M2434CutLeaf105
import M2434CutLeaf106
import M2434CutLeaf107
import M2434CutLeaf108
import M2434CutLeaf109
import M2434CutLeaf110
import M2434CutLeaf111
namespace ShanDenseSemantics.FanoMinus.M2434Census
theorem range96 (i : Nat) (hl : 96 ≤ i) (hu : i < 112) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=96 ∨ i=97 ∨ i=98 ∨ i=99 ∨ i=100 ∨ i=101 ∨ i=102 ∨ i=103 ∨ i=104 ∨ i=105 ∨ i=106 ∨ i=107 ∨ i=108 ∨ i=109 ∨ i=110 ∨ i=111 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf96 hW
  · exact leaf97 hW
  · exact leaf98 hW
  · exact leaf99 hW
  · exact leaf100 hW
  · exact leaf101 hW
  · exact leaf102 hW
  · exact leaf103 hW
  · exact leaf104 hW
  · exact leaf105 hW
  · exact leaf106 hW
  · exact leaf107 hW
  · exact leaf108 hW
  · exact leaf109 hW
  · exact leaf110 hW
  · exact leaf111 hW
#print axioms range96
end ShanDenseSemantics.FanoMinus.M2434Census
