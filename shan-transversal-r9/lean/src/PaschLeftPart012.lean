import PaschLeftPart011

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase108 : maxBlock inLeft LeftS4 [8321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase109 : maxBlock inLeft LeftS4 [386,8321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase110 : maxBlock inLeft LeftS4 [642,8321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase111 : maxBlock inLeft LeftS4 [1154,8321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase112 : maxBlock inLeft LeftS4 [2178,8321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase113 : maxBlock inLeft LeftS4 [4226,8321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase114 : maxBlock inLeft LeftS3 [8321,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [8321,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [8321,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [8321,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [8321,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [8321,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [8321,7,56,1792,6400,10752,13312] 8322) = false := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase108, Leftcase109, Leftcase110, Leftcase111, Leftcase112, Leftcase113, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase115 : maxBlock inLeft LeftS3 [322,8321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase116 : maxBlock inLeft LeftS3 [8258,8321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
