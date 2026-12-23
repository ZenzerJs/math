import M2424CutLeaf128
import M2424CutLeaf129
import M2424CutLeaf130
import M2424CutLeaf131
import M2424CutLeaf132
import M2424CutLeaf133
import M2424CutLeaf134
import M2424CutLeaf135
import M2424CutLeaf136
import M2424CutLeaf137
import M2424CutLeaf138
import M2424CutLeaf139
import M2424CutLeaf140
import M2424CutLeaf141
import M2424CutLeaf142
import M2424CutLeaf143
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range128 (i : Nat) (hl : 128 ≤ i) (hu : i < 144) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=128 ∨ i=129 ∨ i=130 ∨ i=131 ∨ i=132 ∨ i=133 ∨ i=134 ∨ i=135 ∨ i=136 ∨ i=137 ∨ i=138 ∨ i=139 ∨ i=140 ∨ i=141 ∨ i=142 ∨ i=143 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf128 hW
  · exact leaf129 hW
  · exact leaf130 hW
  · exact leaf131 hW
  · exact leaf132 hW
  · exact leaf133 hW
  · exact leaf134 hW
  · exact leaf135 hW
  · exact leaf136 hW
  · exact leaf137 hW
  · exact leaf138 hW
  · exact leaf139 hW
  · exact leaf140 hW
  · exact leaf141 hW
  · exact leaf142 hW
  · exact leaf143 hW
#print axioms range128
end ShanDenseSemantics.FanoMinus.M2424Census
