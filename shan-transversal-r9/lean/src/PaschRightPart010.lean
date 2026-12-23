import PaschRightPart009

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase90 : maxBlock inRight RightS4 [656,2184,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase91 : maxBlock inRight RightS4 [1168,2184,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase92 : maxBlock inRight RightS4 [4240,2184,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase93 : maxBlock inRight RightS4 [8336,2184,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase94 : maxBlock inRight RightS3 [2184,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [2184,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [2184,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [2184,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [2184,7,56,1792,6400,10752,13312] 2192) = false := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [2184,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [2184,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase88, Rightcase89, Rightcase90, Rightcase91, Rightcase92, Rightcase93, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase95 : maxBlock inRight RightS3 [1104,2184,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase96 : maxBlock inRight RightS3 [2128,2184,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase97 : maxBlock inRight RightS2 [2184,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [2184,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [2184,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [2184,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [2184,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [2184,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [2184,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase94, Rightcase95, Rightcase96, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase98 : maxBlock inRight RightS4 [4232,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
