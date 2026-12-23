import PaschRightPart022

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase207 : maxBlock inRight RightS3 [336,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase208 : maxBlock inRight RightS3 [592,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase209 : maxBlock inRight RightS3 [1104,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase210 : maxBlock inRight RightS3 [4176,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase211 : maxBlock inRight RightS3 [8272,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase212 : maxBlock inRight RightS2 [2120,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [2120,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [2120,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [2120,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [2120,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [2120,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [2120,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase206, Rightcase207, Rightcase208, Rightcase209, Rightcase210, Rightcase211, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase213 : maxBlock inRight RightS3 [392,2120,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase214 : maxBlock inRight RightS3 [336,392,2120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase215 : maxBlock inRight RightS3 [8272,392,2120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
