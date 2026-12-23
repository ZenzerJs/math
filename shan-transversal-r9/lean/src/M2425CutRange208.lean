import M2425CutLeaf208
import M2425CutLeaf209
import M2425CutLeaf210
import M2425CutLeaf211
import M2425CutLeaf212
import M2425CutLeaf213
import M2425CutLeaf214
import M2425CutLeaf215
import M2425CutLeaf216
import M2425CutLeaf217
import M2425CutLeaf218
import M2425CutLeaf219
import M2425CutLeaf220
import M2425CutLeaf221
import M2425CutLeaf222
import M2425CutLeaf223
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range208 (i : Nat) (hl : 208 ≤ i) (hu : i < 224) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=208 ∨ i=209 ∨ i=210 ∨ i=211 ∨ i=212 ∨ i=213 ∨ i=214 ∨ i=215 ∨ i=216 ∨ i=217 ∨ i=218 ∨ i=219 ∨ i=220 ∨ i=221 ∨ i=222 ∨ i=223 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf208 hW
  · exact leaf209 hW
  · exact leaf210 hW
  · exact leaf211 hW
  · exact leaf212 hW
  · exact leaf213 hW
  · exact leaf214 hW
  · exact leaf215 hW
  · exact leaf216 hW
  · exact leaf217 hW
  · exact leaf218 hW
  · exact leaf219 hW
  · exact leaf220 hW
  · exact leaf221 hW
  · exact leaf222 hW
  · exact leaf223 hW
#print axioms range208
end ShanDenseSemantics.FanoMinus.M2425Census
