import PaschRightPart021

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase198 : maxBlock inRight RightS3 [8328,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase199 : maxBlock inRight RightS3 [336,8328,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase200 : maxBlock inRight RightS3 [8272,8328,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase201 : maxBlock inRight RightS2 [8328,1096,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [8328,1096,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase198, Rightcase199, Rightcase200, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase202 : maxBlock inRight RightS1 [1096,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 392 && admissible 4 [1096,7,56,1792,6400,10752,13312] 392) = true := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [1096,7,56,1792,6400,10752,13312] 648) = true := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [1096,7,56,1792,6400,10752,13312] 1160) = false := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [1096,7,56,1792,6400,10752,13312] 2184) = true := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [1096,7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [1096,7,56,1792,6400,10752,13312] 8328) = true := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase184, Rightcase188, Rightcase192, Rightcase193, Rightcase197, Rightcase201, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase203 : maxBlock inRight RightS4 [2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase204 : maxBlock inRight RightS4 [1168,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase205 : maxBlock inRight RightS4 [2192,2120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase206 : maxBlock inRight RightS3 [2120,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [2120,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [2120,7,56,1792,6400,10752,13312] 656) = false := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [2120,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [2120,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [2120,7,56,1792,6400,10752,13312] 4240) = false := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [2120,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase203, Rightcase204, Rightcase205, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
