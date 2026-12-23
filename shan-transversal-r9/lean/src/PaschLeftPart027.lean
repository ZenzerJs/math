import PaschLeftPart026

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase243 : maxBlock inLeft LeftS3 [8258,385,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase244 : maxBlock inLeft LeftS2 [385,4161,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [385,4161,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase241, Leftcase242, Leftcase243, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase245 : maxBlock inLeft LeftS2 [641,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase246 : maxBlock inLeft LeftS3 [1153,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase247 : maxBlock inLeft LeftS3 [1090,1153,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase248 : maxBlock inLeft LeftS3 [2114,1153,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase249 : maxBlock inLeft LeftS2 [1153,4161,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [1153,4161,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase246, Leftcase247, Leftcase248, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase250 : maxBlock inLeft LeftS3 [2177,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase251 : maxBlock inLeft LeftS3 [1090,2177,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
