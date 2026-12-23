import PaschRightPart024

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase225 : maxBlock inRight RightS2 [4232,2120,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4232,2120,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase222, Rightcase223, Rightcase224, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase226 : maxBlock inRight RightS3 [8328,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase227 : maxBlock inRight RightS3 [336,8328,2120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase228 : maxBlock inRight RightS3 [8272,8328,2120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase229 : maxBlock inRight RightS2 [8328,2120,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [8328,2120,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase226, Rightcase227, Rightcase228, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase230 : maxBlock inRight RightS1 [2120,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 392 && admissible 4 [2120,7,56,1792,6400,10752,13312] 392) = true := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [2120,7,56,1792,6400,10752,13312] 648) = true := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [2120,7,56,1792,6400,10752,13312] 1160) = true := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [2120,7,56,1792,6400,10752,13312] 2184) = false := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [2120,7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [2120,7,56,1792,6400,10752,13312] 8328) = true := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase212, Rightcase216, Rightcase220, Rightcase221, Rightcase225, Rightcase229, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase231 : maxBlock inRight RightS4 [4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase232 : maxBlock inRight RightS4 [656,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase233 : maxBlock inRight RightS4 [4240,4168,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
