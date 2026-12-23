import PaschLeftPart024

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase225 : maxBlock inLeft LeftS2 [4225,2113,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [4225,2113,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase222, Leftcase223, Leftcase224, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase226 : maxBlock inLeft LeftS3 [8321,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase227 : maxBlock inLeft LeftS3 [322,8321,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase228 : maxBlock inLeft LeftS3 [8258,8321,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase229 : maxBlock inLeft LeftS2 [8321,2113,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [8321,2113,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase226, Leftcase227, Leftcase228, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase230 : maxBlock inLeft LeftS1 [2113,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 385 && admissible 4 [2113,7,56,1792,6400,10752,13312] 385) = true := by decide +kernel
  have h1 : (!false && inLeft 641 && admissible 4 [2113,7,56,1792,6400,10752,13312] 641) = true := by decide +kernel
  have h2 : (!false && inLeft 1153 && admissible 4 [2113,7,56,1792,6400,10752,13312] 1153) = true := by decide +kernel
  have h3 : (!false && inLeft 2177 && admissible 4 [2113,7,56,1792,6400,10752,13312] 2177) = false := by decide +kernel
  have h4 : (!false && inLeft 4225 && admissible 4 [2113,7,56,1792,6400,10752,13312] 4225) = true := by decide +kernel
  have h5 : (!false && inLeft 8321 && admissible 4 [2113,7,56,1792,6400,10752,13312] 8321) = true := by decide +kernel
  rw [LeftS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase212, Leftcase216, Leftcase220, Leftcase221, Leftcase225, Leftcase229, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase231 : maxBlock inLeft LeftS4 [4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase232 : maxBlock inLeft LeftS4 [642,4161,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase233 : maxBlock inLeft LeftS4 [4226,4161,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
