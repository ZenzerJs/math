import PaschRightPart016

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase153 : maxBlock inRight RightS3 [2128,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase154 : maxBlock inRight RightS3 [4176,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase155 : maxBlock inRight RightS3 [8272,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase156 : maxBlock inRight RightS2 [584,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [584,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [584,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [584,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [584,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [584,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [584,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase150, Rightcase151, Rightcase152, Rightcase153, Rightcase154, Rightcase155, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase157 : maxBlock inRight RightS3 [392,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase158 : maxBlock inRight RightS3 [336,392,584,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase159 : maxBlock inRight RightS3 [8272,392,584,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase160 : maxBlock inRight RightS2 [392,584,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [392,584,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase157, Rightcase158, Rightcase159, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase161 : maxBlock inRight RightS3 [1160,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
