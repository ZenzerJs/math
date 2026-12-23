import PaschLeftPart029

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase270 : maxBlock inLeft LeftS3 [641,8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase271 : maxBlock inLeft LeftS3 [578,641,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase272 : maxBlock inLeft LeftS3 [4162,641,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase273 : maxBlock inLeft LeftS2 [641,8257,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [641,8257,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase270, Leftcase271, Leftcase272, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase274 : maxBlock inLeft LeftS3 [1153,8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase275 : maxBlock inLeft LeftS3 [1090,1153,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase276 : maxBlock inLeft LeftS3 [2114,1153,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase277 : maxBlock inLeft LeftS2 [1153,8257,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [1153,8257,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase274, Leftcase275, Leftcase276, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase278 : maxBlock inLeft LeftS3 [2177,8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
