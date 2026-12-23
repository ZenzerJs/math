import M2425CutLeaf352
import M2425CutLeaf353
import M2425CutLeaf354
import M2425CutLeaf355
import M2425CutLeaf356
import M2425CutLeaf357
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range352 (i : Nat) (hl : 352 ≤ i) (hu : i < 358) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=352 ∨ i=353 ∨ i=354 ∨ i=355 ∨ i=356 ∨ i=357 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf352 hW
  · exact leaf353 hW
  · exact leaf354 hW
  · exact leaf355 hW
  · exact leaf356 hW
  · exact leaf357 hW
#print axioms range352
end ShanDenseSemantics.FanoMinus.M2425Census
