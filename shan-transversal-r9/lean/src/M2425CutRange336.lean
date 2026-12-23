import M2425CutLeaf336
import M2425CutLeaf337
import M2425CutLeaf338
import M2425CutLeaf339
import M2425CutLeaf340
import M2425CutLeaf341
import M2425CutLeaf342
import M2425CutLeaf343
import M2425CutLeaf344
import M2425CutLeaf345
import M2425CutLeaf346
import M2425CutLeaf347
import M2425CutLeaf348
import M2425CutLeaf349
import M2425CutLeaf350
import M2425CutLeaf351
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range336 (i : Nat) (hl : 336 ≤ i) (hu : i < 352) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=336 ∨ i=337 ∨ i=338 ∨ i=339 ∨ i=340 ∨ i=341 ∨ i=342 ∨ i=343 ∨ i=344 ∨ i=345 ∨ i=346 ∨ i=347 ∨ i=348 ∨ i=349 ∨ i=350 ∨ i=351 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf336 hW
  · exact leaf337 hW
  · exact leaf338 hW
  · exact leaf339 hW
  · exact leaf340 hW
  · exact leaf341 hW
  · exact leaf342 hW
  · exact leaf343 hW
  · exact leaf344 hW
  · exact leaf345 hW
  · exact leaf346 hW
  · exact leaf347 hW
  · exact leaf348 hW
  · exact leaf349 hW
  · exact leaf350 hW
  · exact leaf351 hW
#print axioms range336
end ShanDenseSemantics.FanoMinus.M2425Census
