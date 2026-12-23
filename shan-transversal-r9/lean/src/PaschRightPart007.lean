import PaschRightPart006

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase63 : maxBlock inRight RightS4 [8336,392,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase64 : maxBlock inRight RightS3 [392,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [392,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [392,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [392,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [392,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [392,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [392,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase58, Rightcase59, Rightcase60, Rightcase61, Rightcase62, Rightcase63, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase65 : maxBlock inRight RightS3 [336,392,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase66 : maxBlock inRight RightS3 [8272,392,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase67 : maxBlock inRight RightS2 [392,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [392,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [392,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [392,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [392,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [392,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [392,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase64, Rightcase65, Rightcase66, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase68 : maxBlock inRight RightS4 [648,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase69 : maxBlock inRight RightS4 [400,648,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase70 : maxBlock inRight RightS4 [1168,648,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase71 : maxBlock inRight RightS4 [2192,648,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
