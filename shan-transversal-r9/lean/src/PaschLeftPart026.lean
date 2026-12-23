import PaschLeftPart025

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase234 : maxBlock inLeft LeftS3 [4161,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [4161,7,56,1792,6400,10752,13312] 386) = false := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [4161,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [4161,7,56,1792,6400,10752,13312] 1154) = false := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [4161,7,56,1792,6400,10752,13312] 2178) = false := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [4161,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [4161,7,56,1792,6400,10752,13312] 8322) = false := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase231, Leftcase232, Leftcase233, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase235 : maxBlock inLeft LeftS3 [322,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase236 : maxBlock inLeft LeftS3 [578,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase237 : maxBlock inLeft LeftS3 [1090,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase238 : maxBlock inLeft LeftS3 [2114,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase239 : maxBlock inLeft LeftS3 [8258,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase240 : maxBlock inLeft LeftS2 [4161,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [4161,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [4161,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [4161,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [4161,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [4161,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [4161,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase234, Leftcase235, Leftcase236, Leftcase237, Leftcase238, Leftcase239, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase241 : maxBlock inLeft LeftS3 [385,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase242 : maxBlock inLeft LeftS3 [322,385,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
