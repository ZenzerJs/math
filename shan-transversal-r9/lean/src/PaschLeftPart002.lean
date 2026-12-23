import PaschLeftPart001

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase18 : maxBlock inLeft LeftS4 [2178,322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase19 : maxBlock inLeft LeftS4 [4226,322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase20 : maxBlock inLeft LeftS4 [8322,322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase21 : maxBlock inLeft LeftS3 [322,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [322,7,56,1792,6400,10752,13312] 386) = false := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [322,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [322,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [322,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [322,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [322,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase15, Leftcase16, Leftcase17, Leftcase18, Leftcase19, Leftcase20, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase22 : maxBlock inLeft LeftS4 [578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase23 : maxBlock inLeft LeftS4 [386,578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase24 : maxBlock inLeft LeftS4 [1154,578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase25 : maxBlock inLeft LeftS4 [2178,578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase26 : maxBlock inLeft LeftS4 [4226,578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
