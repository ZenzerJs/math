import PaschRightPart010

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase99 : maxBlock inRight RightS4 [400,4232,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase100 : maxBlock inRight RightS4 [656,4232,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase101 : maxBlock inRight RightS4 [1168,4232,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase102 : maxBlock inRight RightS4 [2192,4232,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase103 : maxBlock inRight RightS4 [8336,4232,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase104 : maxBlock inRight RightS3 [4232,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [4232,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [4232,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [4232,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [4232,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [4232,7,56,1792,6400,10752,13312] 4240) = false := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [4232,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase98, Rightcase99, Rightcase100, Rightcase101, Rightcase102, Rightcase103, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase105 : maxBlock inRight RightS3 [592,4232,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase106 : maxBlock inRight RightS3 [4176,4232,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase107 : maxBlock inRight RightS2 [4232,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [4232,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4232,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4232,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4232,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4232,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4232,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase104, Rightcase105, Rightcase106, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
