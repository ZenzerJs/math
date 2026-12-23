import PaschLeftPart027

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase252 : maxBlock inLeft LeftS3 [2114,2177,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase253 : maxBlock inLeft LeftS2 [2177,4161,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [2177,4161,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase250, Leftcase251, Leftcase252, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase254 : maxBlock inLeft LeftS3 [8321,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase255 : maxBlock inLeft LeftS3 [322,8321,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase256 : maxBlock inLeft LeftS3 [8258,8321,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase257 : maxBlock inLeft LeftS2 [8321,4161,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [8321,4161,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase254, Leftcase255, Leftcase256, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase258 : maxBlock inLeft LeftS1 [4161,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 385 && admissible 4 [4161,7,56,1792,6400,10752,13312] 385) = true := by decide +kernel
  have h1 : (!false && inLeft 641 && admissible 4 [4161,7,56,1792,6400,10752,13312] 641) = true := by decide +kernel
  have h2 : (!false && inLeft 1153 && admissible 4 [4161,7,56,1792,6400,10752,13312] 1153) = true := by decide +kernel
  have h3 : (!false && inLeft 2177 && admissible 4 [4161,7,56,1792,6400,10752,13312] 2177) = true := by decide +kernel
  have h4 : (!false && inLeft 4225 && admissible 4 [4161,7,56,1792,6400,10752,13312] 4225) = false := by decide +kernel
  have h5 : (!false && inLeft 8321 && admissible 4 [4161,7,56,1792,6400,10752,13312] 8321) = true := by decide +kernel
  rw [LeftS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase240, Leftcase244, Leftcase245, Leftcase249, Leftcase253, Leftcase257, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase259 : maxBlock inLeft LeftS4 [8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase260 : maxBlock inLeft LeftS4 [386,8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
