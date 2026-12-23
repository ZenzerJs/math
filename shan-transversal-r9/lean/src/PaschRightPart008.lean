import PaschRightPart007

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase72 : maxBlock inRight RightS4 [4240,648,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase73 : maxBlock inRight RightS4 [8336,648,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase74 : maxBlock inRight RightS3 [648,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [648,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [648,7,56,1792,6400,10752,13312] 656) = false := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [648,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [648,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [648,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [648,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase68, Rightcase69, Rightcase70, Rightcase71, Rightcase72, Rightcase73, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase75 : maxBlock inRight RightS3 [592,648,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase76 : maxBlock inRight RightS3 [4176,648,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase77 : maxBlock inRight RightS2 [648,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [648,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [648,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [648,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [648,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [648,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [648,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase74, Rightcase75, Rightcase76, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase78 : maxBlock inRight RightS4 [1160,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase79 : maxBlock inRight RightS4 [400,1160,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase80 : maxBlock inRight RightS4 [656,1160,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
