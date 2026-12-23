import PaschLeftPart015

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase144 : maxBlock inLeft LeftS2 [4225,321,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [4225,321,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase141, Leftcase142, Leftcase143, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase145 : maxBlock inLeft LeftS2 [8321,321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase146 : maxBlock inLeft LeftS1 [321,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 385 && admissible 4 [321,7,56,1792,6400,10752,13312] 385) = false := by decide +kernel
  have h1 : (!false && inLeft 641 && admissible 4 [321,7,56,1792,6400,10752,13312] 641) = true := by decide +kernel
  have h2 : (!false && inLeft 1153 && admissible 4 [321,7,56,1792,6400,10752,13312] 1153) = true := by decide +kernel
  have h3 : (!false && inLeft 2177 && admissible 4 [321,7,56,1792,6400,10752,13312] 2177) = true := by decide +kernel
  have h4 : (!false && inLeft 4225 && admissible 4 [321,7,56,1792,6400,10752,13312] 4225) = true := by decide +kernel
  have h5 : (!false && inLeft 8321 && admissible 4 [321,7,56,1792,6400,10752,13312] 8321) = true := by decide +kernel
  rw [LeftS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase128, Leftcase132, Leftcase136, Leftcase140, Leftcase144, Leftcase145, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase147 : maxBlock inLeft LeftS4 [577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase148 : maxBlock inLeft LeftS4 [642,577,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase149 : maxBlock inLeft LeftS4 [4226,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase150 : maxBlock inLeft LeftS3 [577,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [577,7,56,1792,6400,10752,13312] 386) = false := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [577,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [577,7,56,1792,6400,10752,13312] 1154) = false := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [577,7,56,1792,6400,10752,13312] 2178) = false := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [577,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [577,7,56,1792,6400,10752,13312] 8322) = false := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase147, Leftcase148, Leftcase149, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase151 : maxBlock inLeft LeftS3 [322,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase152 : maxBlock inLeft LeftS3 [1090,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
