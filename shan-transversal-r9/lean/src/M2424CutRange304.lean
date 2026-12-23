import M2424CutLeaf304
import M2424CutLeaf305
import M2424CutLeaf306
import M2424CutLeaf307
import M2424CutLeaf308
import M2424CutLeaf309
import M2424CutLeaf310
import M2424CutLeaf311
import M2424CutLeaf312
import M2424CutLeaf313
import M2424CutLeaf314
import M2424CutLeaf315
import M2424CutLeaf316
import M2424CutLeaf317
import M2424CutLeaf318
import M2424CutLeaf319
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range304 (i : Nat) (hl : 304 ≤ i) (hu : i < 320) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=304 ∨ i=305 ∨ i=306 ∨ i=307 ∨ i=308 ∨ i=309 ∨ i=310 ∨ i=311 ∨ i=312 ∨ i=313 ∨ i=314 ∨ i=315 ∨ i=316 ∨ i=317 ∨ i=318 ∨ i=319 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf304 hW
  · exact leaf305 hW
  · exact leaf306 hW
  · exact leaf307 hW
  · exact leaf308 hW
  · exact leaf309 hW
  · exact leaf310 hW
  · exact leaf311 hW
  · exact leaf312 hW
  · exact leaf313 hW
  · exact leaf314 hW
  · exact leaf315 hW
  · exact leaf316 hW
  · exact leaf317 hW
  · exact leaf318 hW
  · exact leaf319 hW
#print axioms range304
end ShanDenseSemantics.FanoMinus.M2424Census
