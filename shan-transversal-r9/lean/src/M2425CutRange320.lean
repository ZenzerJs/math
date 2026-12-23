import M2425CutLeaf320
import M2425CutLeaf321
import M2425CutLeaf322
import M2425CutLeaf323
import M2425CutLeaf324
import M2425CutLeaf325
import M2425CutLeaf326
import M2425CutLeaf327
import M2425CutLeaf328
import M2425CutLeaf329
import M2425CutLeaf330
import M2425CutLeaf331
import M2425CutLeaf332
import M2425CutLeaf333
import M2425CutLeaf334
import M2425CutLeaf335
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range320 (i : Nat) (hl : 320 ≤ i) (hu : i < 336) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=320 ∨ i=321 ∨ i=322 ∨ i=323 ∨ i=324 ∨ i=325 ∨ i=326 ∨ i=327 ∨ i=328 ∨ i=329 ∨ i=330 ∨ i=331 ∨ i=332 ∨ i=333 ∨ i=334 ∨ i=335 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf320 hW
  · exact leaf321 hW
  · exact leaf322 hW
  · exact leaf323 hW
  · exact leaf324 hW
  · exact leaf325 hW
  · exact leaf326 hW
  · exact leaf327 hW
  · exact leaf328 hW
  · exact leaf329 hW
  · exact leaf330 hW
  · exact leaf331 hW
  · exact leaf332 hW
  · exact leaf333 hW
  · exact leaf334 hW
  · exact leaf335 hW
#print axioms range320
end ShanDenseSemantics.FanoMinus.M2425Census
