import M2425CutLeaf192
import M2425CutLeaf193
import M2425CutLeaf194
import M2425CutLeaf195
import M2425CutLeaf196
import M2425CutLeaf197
import M2425CutLeaf198
import M2425CutLeaf199
import M2425CutLeaf200
import M2425CutLeaf201
import M2425CutLeaf202
import M2425CutLeaf203
import M2425CutLeaf204
import M2425CutLeaf205
import M2425CutLeaf206
import M2425CutLeaf207
namespace ShanDenseSemantics.FanoMinus.M2425Census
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
end ShanDenseSemantics.FanoMinus.M2425Census
