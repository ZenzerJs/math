import PaschLeftPart003

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase36 : maxBlock inLeft LeftS4 [2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase37 : maxBlock inLeft LeftS4 [386,2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase38 : maxBlock inLeft LeftS4 [642,2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase39 : maxBlock inLeft LeftS4 [1154,2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase40 : maxBlock inLeft LeftS4 [4226,2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase41 : maxBlock inLeft LeftS4 [8322,2114,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase42 : maxBlock inLeft LeftS3 [2114,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [2114,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [2114,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [2114,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [2114,7,56,1792,6400,10752,13312] 2178) = false := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [2114,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [2114,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase36, Leftcase37, Leftcase38, Leftcase39, Leftcase40, Leftcase41, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase43 : maxBlock inLeft LeftS4 [4162,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase44 : maxBlock inLeft LeftS4 [386,4162,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
