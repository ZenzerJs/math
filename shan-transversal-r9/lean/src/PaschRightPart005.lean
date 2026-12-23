import PaschRightPart004

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase45 : maxBlock inRight RightS4 [656,4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase46 : maxBlock inRight RightS4 [1168,4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase47 : maxBlock inRight RightS4 [2192,4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase48 : maxBlock inRight RightS4 [8336,4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase49 : maxBlock inRight RightS3 [4176,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [4176,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [4176,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [4176,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [4176,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [4176,7,56,1792,6400,10752,13312] 4240) = false := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [4176,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase43, Rightcase44, Rightcase45, Rightcase46, Rightcase47, Rightcase48, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase50 : maxBlock inRight RightS4 [8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase51 : maxBlock inRight RightS4 [400,8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase52 : maxBlock inRight RightS4 [656,8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase53 : maxBlock inRight RightS4 [1168,8272,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
