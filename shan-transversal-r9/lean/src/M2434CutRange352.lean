import M2434CutLeaf352
import M2434CutLeaf353
import M2434CutLeaf354
import M2434CutLeaf355
import M2434CutLeaf356
import M2434CutLeaf357
namespace ShanDenseSemantics.FanoMinus.M2434Census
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
end ShanDenseSemantics.FanoMinus.M2434Census
