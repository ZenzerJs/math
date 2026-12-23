import PaschRightPart025

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase234 : maxBlock inRight RightS3 [4168,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [4168,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [4168,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [4168,7,56,1792,6400,10752,13312] 1168) = false := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [4168,7,56,1792,6400,10752,13312] 2192) = false := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [4168,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [4168,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase231, Rightcase232, Rightcase233, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase235 : maxBlock inRight RightS3 [336,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase236 : maxBlock inRight RightS3 [592,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase237 : maxBlock inRight RightS3 [1104,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase238 : maxBlock inRight RightS3 [2128,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase239 : maxBlock inRight RightS3 [8272,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase240 : maxBlock inRight RightS2 [4168,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [4168,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4168,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4168,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4168,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4168,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4168,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase234, Rightcase235, Rightcase236, Rightcase237, Rightcase238, Rightcase239, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase241 : maxBlock inRight RightS3 [392,4168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase242 : maxBlock inRight RightS3 [336,392,4168,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
