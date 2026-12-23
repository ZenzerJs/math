import PaschLeftPart021

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase198 : maxBlock inLeft LeftS3 [8321,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase199 : maxBlock inLeft LeftS3 [322,8321,1089,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase200 : maxBlock inLeft LeftS3 [8258,8321,1089,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase201 : maxBlock inLeft LeftS2 [8321,1089,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [8321,1089,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase198, Leftcase199, Leftcase200, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase202 : maxBlock inLeft LeftS1 [1089,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 385 && admissible 4 [1089,7,56,1792,6400,10752,13312] 385) = true := by decide +kernel
  have h1 : (!false && inLeft 641 && admissible 4 [1089,7,56,1792,6400,10752,13312] 641) = true := by decide +kernel
  have h2 : (!false && inLeft 1153 && admissible 4 [1089,7,56,1792,6400,10752,13312] 1153) = false := by decide +kernel
  have h3 : (!false && inLeft 2177 && admissible 4 [1089,7,56,1792,6400,10752,13312] 2177) = true := by decide +kernel
  have h4 : (!false && inLeft 4225 && admissible 4 [1089,7,56,1792,6400,10752,13312] 4225) = true := by decide +kernel
  have h5 : (!false && inLeft 8321 && admissible 4 [1089,7,56,1792,6400,10752,13312] 8321) = true := by decide +kernel
  rw [LeftS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase184, Leftcase188, Leftcase192, Leftcase193, Leftcase197, Leftcase201, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase203 : maxBlock inLeft LeftS4 [2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase204 : maxBlock inLeft LeftS4 [1154,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase205 : maxBlock inLeft LeftS4 [2178,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase206 : maxBlock inLeft LeftS3 [2113,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [2113,7,56,1792,6400,10752,13312] 386) = false := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [2113,7,56,1792,6400,10752,13312] 642) = false := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [2113,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [2113,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [2113,7,56,1792,6400,10752,13312] 4226) = false := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [2113,7,56,1792,6400,10752,13312] 8322) = false := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase203, Leftcase204, Leftcase205, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
