import PaschRightPart005

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase54 : maxBlock inRight RightS4 [2192,8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase55 : maxBlock inRight RightS4 [4240,8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase56 : maxBlock inRight RightS3 [8272,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [8272,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [8272,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [8272,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [8272,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [8272,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [8272,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase50, Rightcase51, Rightcase52, Rightcase53, Rightcase54, Rightcase55, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase57 : maxBlock inRight RightS2 [7,56,1792,6400,10752,13312] = 4 := by
  have h0 : (!false && inRight 336 && admissible 4 [7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase14, Rightcase21, Rightcase28, Rightcase35, Rightcase42, Rightcase49, Rightcase56, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase58 : maxBlock inRight RightS4 [392,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase59 : maxBlock inRight RightS4 [656,392,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase60 : maxBlock inRight RightS4 [1168,392,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase61 : maxBlock inRight RightS4 [2192,392,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase62 : maxBlock inRight RightS4 [4240,392,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
