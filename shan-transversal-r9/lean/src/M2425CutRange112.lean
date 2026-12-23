import M2425CutLeaf112
import M2425CutLeaf113
import M2425CutLeaf114
import M2425CutLeaf115
import M2425CutLeaf116
import M2425CutLeaf117
import M2425CutLeaf118
import M2425CutLeaf119
import M2425CutLeaf120
import M2425CutLeaf121
import M2425CutLeaf122
import M2425CutLeaf123
import M2425CutLeaf124
import M2425CutLeaf125
import M2425CutLeaf126
import M2425CutLeaf127
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range112 (i : Nat) (hl : 112 ≤ i) (hu : i < 128) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=112 ∨ i=113 ∨ i=114 ∨ i=115 ∨ i=116 ∨ i=117 ∨ i=118 ∨ i=119 ∨ i=120 ∨ i=121 ∨ i=122 ∨ i=123 ∨ i=124 ∨ i=125 ∨ i=126 ∨ i=127 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf112 hW
  · exact leaf113 hW
  · exact leaf114 hW
  · exact leaf115 hW
  · exact leaf116 hW
  · exact leaf117 hW
  · exact leaf118 hW
  · exact leaf119 hW
  · exact leaf120 hW
  · exact leaf121 hW
  · exact leaf122 hW
  · exact leaf123 hW
  · exact leaf124 hW
  · exact leaf125 hW
  · exact leaf126 hW
  · exact leaf127 hW
#print axioms range112
end ShanDenseSemantics.FanoMinus.M2425Census
