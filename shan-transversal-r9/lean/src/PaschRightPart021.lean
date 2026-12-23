import PaschRightPart020

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase189 : maxBlock inRight RightS3 [648,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase190 : maxBlock inRight RightS3 [592,648,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase191 : maxBlock inRight RightS3 [4176,648,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase192 : maxBlock inRight RightS2 [648,1096,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [648,1096,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase189, Rightcase190, Rightcase191, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase193 : maxBlock inRight RightS2 [2184,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase194 : maxBlock inRight RightS3 [4232,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase195 : maxBlock inRight RightS3 [592,4232,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase196 : maxBlock inRight RightS3 [4176,4232,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase197 : maxBlock inRight RightS2 [4232,1096,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4232,1096,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase194, Rightcase195, Rightcase196, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
