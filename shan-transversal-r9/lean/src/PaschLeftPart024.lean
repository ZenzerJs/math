import PaschLeftPart023

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase216 : maxBlock inLeft LeftS2 [385,2113,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [385,2113,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase213, Leftcase214, Leftcase215, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase217 : maxBlock inLeft LeftS3 [641,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase218 : maxBlock inLeft LeftS3 [578,641,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase219 : maxBlock inLeft LeftS3 [4162,641,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase220 : maxBlock inLeft LeftS2 [641,2113,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [641,2113,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase217, Leftcase218, Leftcase219, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase221 : maxBlock inLeft LeftS2 [1153,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase222 : maxBlock inLeft LeftS3 [4225,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase223 : maxBlock inLeft LeftS3 [578,4225,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase224 : maxBlock inLeft LeftS3 [4162,4225,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
