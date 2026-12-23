import M2425CutLeaf240
import M2425CutLeaf241
import M2425CutLeaf242
import M2425CutLeaf243
import M2425CutLeaf244
import M2425CutLeaf245
import M2425CutLeaf246
import M2425CutLeaf247
import M2425CutLeaf248
import M2425CutLeaf249
import M2425CutLeaf250
import M2425CutLeaf251
import M2425CutLeaf252
import M2425CutLeaf253
import M2425CutLeaf254
import M2425CutLeaf255
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range240 (i : Nat) (hl : 240 ≤ i) (hu : i < 256) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=240 ∨ i=241 ∨ i=242 ∨ i=243 ∨ i=244 ∨ i=245 ∨ i=246 ∨ i=247 ∨ i=248 ∨ i=249 ∨ i=250 ∨ i=251 ∨ i=252 ∨ i=253 ∨ i=254 ∨ i=255 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf240 hW
  · exact leaf241 hW
  · exact leaf242 hW
  · exact leaf243 hW
  · exact leaf244 hW
  · exact leaf245 hW
  · exact leaf246 hW
  · exact leaf247 hW
  · exact leaf248 hW
  · exact leaf249 hW
  · exact leaf250 hW
  · exact leaf251 hW
  · exact leaf252 hW
  · exact leaf253 hW
  · exact leaf254 hW
  · exact leaf255 hW
#print axioms range240
end ShanDenseSemantics.FanoMinus.M2425Census
