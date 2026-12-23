import PaschLeftPart002

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase27 : maxBlock inLeft LeftS4 [8322,578,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase28 : maxBlock inLeft LeftS3 [578,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [578,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [578,7,56,1792,6400,10752,13312] 642) = false := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [578,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [578,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [578,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [578,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase22, Leftcase23, Leftcase24, Leftcase25, Leftcase26, Leftcase27, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase29 : maxBlock inLeft LeftS4 [1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase30 : maxBlock inLeft LeftS4 [386,1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase31 : maxBlock inLeft LeftS4 [642,1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase32 : maxBlock inLeft LeftS4 [2178,1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase33 : maxBlock inLeft LeftS4 [4226,1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase34 : maxBlock inLeft LeftS4 [8322,1090,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase35 : maxBlock inLeft LeftS3 [1090,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [1090,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [1090,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [1090,7,56,1792,6400,10752,13312] 1154) = false := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [1090,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [1090,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [1090,7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase29, Leftcase30, Leftcase31, Leftcase32, Leftcase33, Leftcase34, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
