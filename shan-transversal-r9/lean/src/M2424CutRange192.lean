import M2424CutLeaf192
import M2424CutLeaf193
import M2424CutLeaf194
import M2424CutLeaf195
import M2424CutLeaf196
import M2424CutLeaf197
import M2424CutLeaf198
import M2424CutLeaf199
import M2424CutLeaf200
import M2424CutLeaf201
import M2424CutLeaf202
import M2424CutLeaf203
import M2424CutLeaf204
import M2424CutLeaf205
import M2424CutLeaf206
import M2424CutLeaf207
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range192 (i : Nat) (hl : 192 ≤ i) (hu : i < 208) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=192 ∨ i=193 ∨ i=194 ∨ i=195 ∨ i=196 ∨ i=197 ∨ i=198 ∨ i=199 ∨ i=200 ∨ i=201 ∨ i=202 ∨ i=203 ∨ i=204 ∨ i=205 ∨ i=206 ∨ i=207 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf192 hW
  · exact leaf193 hW
  · exact leaf194 hW
  · exact leaf195 hW
  · exact leaf196 hW
  · exact leaf197 hW
  · exact leaf198 hW
  · exact leaf199 hW
  · exact leaf200 hW
  · exact leaf201 hW
  · exact leaf202 hW
  · exact leaf203 hW
  · exact leaf204 hW
  · exact leaf205 hW
  · exact leaf206 hW
  · exact leaf207 hW
#print axioms range192
end ShanDenseSemantics.FanoMinus.M2424Census
