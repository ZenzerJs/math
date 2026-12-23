import PaschLeftPart006

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase63 : maxBlock inLeft LeftS4 [8322,385,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase64 : maxBlock inLeft LeftS3 [385,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [385,7,56,1792,6400,10752,13312] 386) = false := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [385,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [385,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [385,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [385,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [385,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase58, Leftcase59, Leftcase60, Leftcase61, Leftcase62, Leftcase63, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase65 : maxBlock inLeft LeftS3 [322,385,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase66 : maxBlock inLeft LeftS3 [8258,385,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase67 : maxBlock inLeft LeftS2 [385,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [385,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [385,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [385,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [385,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [385,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [385,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase64, Leftcase65, Leftcase66, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase68 : maxBlock inLeft LeftS4 [641,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase69 : maxBlock inLeft LeftS4 [386,641,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase70 : maxBlock inLeft LeftS4 [1154,641,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase71 : maxBlock inLeft LeftS4 [2178,641,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
