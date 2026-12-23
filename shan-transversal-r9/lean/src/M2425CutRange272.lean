import M2425CutLeaf272
import M2425CutLeaf273
import M2425CutLeaf274
import M2425CutLeaf275
import M2425CutLeaf276
import M2425CutLeaf277
import M2425CutLeaf278
import M2425CutLeaf279
import M2425CutLeaf280
import M2425CutLeaf281
import M2425CutLeaf282
import M2425CutLeaf283
import M2425CutLeaf284
import M2425CutLeaf285
import M2425CutLeaf286
import M2425CutLeaf287
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range272 (i : Nat) (hl : 272 ≤ i) (hu : i < 288) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=272 ∨ i=273 ∨ i=274 ∨ i=275 ∨ i=276 ∨ i=277 ∨ i=278 ∨ i=279 ∨ i=280 ∨ i=281 ∨ i=282 ∨ i=283 ∨ i=284 ∨ i=285 ∨ i=286 ∨ i=287 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf272 hW
  · exact leaf273 hW
  · exact leaf274 hW
  · exact leaf275 hW
  · exact leaf276 hW
  · exact leaf277 hW
  · exact leaf278 hW
  · exact leaf279 hW
  · exact leaf280 hW
  · exact leaf281 hW
  · exact leaf282 hW
  · exact leaf283 hW
  · exact leaf284 hW
  · exact leaf285 hW
  · exact leaf286 hW
  · exact leaf287 hW
#print axioms range272
end ShanDenseSemantics.FanoMinus.M2425Census
