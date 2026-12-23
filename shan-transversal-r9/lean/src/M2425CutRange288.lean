import M2425CutLeaf288
import M2425CutLeaf289
import M2425CutLeaf290
import M2425CutLeaf291
import M2425CutLeaf292
import M2425CutLeaf293
import M2425CutLeaf294
import M2425CutLeaf295
import M2425CutLeaf296
import M2425CutLeaf297
import M2425CutLeaf298
import M2425CutLeaf299
import M2425CutLeaf300
import M2425CutLeaf301
import M2425CutLeaf302
import M2425CutLeaf303
namespace ShanDenseSemantics.FanoMinus.M2425Census
theorem range288 (i : Nat) (hl : 288 ≤ i) (hu : i < 304) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=288 ∨ i=289 ∨ i=290 ∨ i=291 ∨ i=292 ∨ i=293 ∨ i=294 ∨ i=295 ∨ i=296 ∨ i=297 ∨ i=298 ∨ i=299 ∨ i=300 ∨ i=301 ∨ i=302 ∨ i=303 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf288 hW
  · exact leaf289 hW
  · exact leaf290 hW
  · exact leaf291 hW
  · exact leaf292 hW
  · exact leaf293 hW
  · exact leaf294 hW
  · exact leaf295 hW
  · exact leaf296 hW
  · exact leaf297 hW
  · exact leaf298 hW
  · exact leaf299 hW
  · exact leaf300 hW
  · exact leaf301 hW
  · exact leaf302 hW
  · exact leaf303 hW
#print axioms range288
end ShanDenseSemantics.FanoMinus.M2425Census
