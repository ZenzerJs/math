import PaschRightPart029

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase270 : maxBlock inRight RightS3 [648,8264,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase271 : maxBlock inRight RightS3 [592,648,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase272 : maxBlock inRight RightS3 [4176,648,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase273 : maxBlock inRight RightS2 [648,8264,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [648,8264,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase270, Rightcase271, Rightcase272, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase274 : maxBlock inRight RightS3 [1160,8264,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase275 : maxBlock inRight RightS3 [1104,1160,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase276 : maxBlock inRight RightS3 [2128,1160,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase277 : maxBlock inRight RightS2 [1160,8264,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [1160,8264,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase274, Rightcase275, Rightcase276, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase278 : maxBlock inRight RightS3 [2184,8264,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
