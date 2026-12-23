import M2424CutLeaf256
import M2424CutLeaf257
import M2424CutLeaf258
import M2424CutLeaf259
import M2424CutLeaf260
import M2424CutLeaf261
import M2424CutLeaf262
import M2424CutLeaf263
import M2424CutLeaf264
import M2424CutLeaf265
import M2424CutLeaf266
import M2424CutLeaf267
import M2424CutLeaf268
import M2424CutLeaf269
import M2424CutLeaf270
import M2424CutLeaf271
namespace ShanDenseSemantics.FanoMinus.M2424Census
theorem range256 (i : Nat) (hl : 256 ≤ i) (hu : i < 272) :
    Covers (run (localCut i)) := by
  intro W hW
  have cases : i=256 ∨ i=257 ∨ i=258 ∨ i=259 ∨ i=260 ∨ i=261 ∨ i=262 ∨ i=263 ∨ i=264 ∨ i=265 ∨ i=266 ∨ i=267 ∨ i=268 ∨ i=269 ∨ i=270 ∨ i=271 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf256 hW
  · exact leaf257 hW
  · exact leaf258 hW
  · exact leaf259 hW
  · exact leaf260 hW
  · exact leaf261 hW
  · exact leaf262 hW
  · exact leaf263 hW
  · exact leaf264 hW
  · exact leaf265 hW
  · exact leaf266 hW
  · exact leaf267 hW
  · exact leaf268 hW
  · exact leaf269 hW
  · exact leaf270 hW
  · exact leaf271 hW
#print axioms range256
end ShanDenseSemantics.FanoMinus.M2424Census
