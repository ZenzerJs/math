import PaschRightPart019

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase180 : maxBlock inRight RightS3 [592,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase181 : maxBlock inRight RightS3 [2128,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase182 : maxBlock inRight RightS3 [4176,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase183 : maxBlock inRight RightS3 [8272,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase184 : maxBlock inRight RightS2 [1096,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [1096,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [1096,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [1096,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [1096,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [1096,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [1096,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase178, Rightcase179, Rightcase180, Rightcase181, Rightcase182, Rightcase183, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase185 : maxBlock inRight RightS3 [392,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase186 : maxBlock inRight RightS3 [336,392,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase187 : maxBlock inRight RightS3 [8272,392,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase188 : maxBlock inRight RightS2 [392,1096,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [392,1096,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase185, Rightcase186, Rightcase187, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
