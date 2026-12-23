import PaschLeftPart008

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase81 : maxBlock inLeft LeftS4 [2178,1153,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase82 : maxBlock inLeft LeftS4 [4226,1153,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase83 : maxBlock inLeft LeftS4 [8322,1153,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase84 : maxBlock inLeft LeftS3 [1153,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [1153,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [1153,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [1153,7,56,1792,6400,10752,13312] 1154) = false := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [1153,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [1153,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [1153,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase78, Leftcase79, Leftcase80, Leftcase81, Leftcase82, Leftcase83, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase85 : maxBlock inLeft LeftS3 [1090,1153,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase86 : maxBlock inLeft LeftS3 [2114,1153,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase87 : maxBlock inLeft LeftS2 [1153,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [1153,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [1153,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [1153,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [1153,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [1153,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [1153,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase84, Leftcase85, Leftcase86, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase88 : maxBlock inLeft LeftS4 [2177,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase89 : maxBlock inLeft LeftS4 [386,2177,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
