import PaschRightPart011

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase108 : maxBlock inRight RightS4 [8328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase109 : maxBlock inRight RightS4 [400,8328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase110 : maxBlock inRight RightS4 [656,8328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase111 : maxBlock inRight RightS4 [1168,8328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase112 : maxBlock inRight RightS4 [2192,8328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase113 : maxBlock inRight RightS4 [4240,8328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase114 : maxBlock inRight RightS3 [8328,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [8328,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [8328,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [8328,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [8328,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [8328,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [8328,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase108, Rightcase109, Rightcase110, Rightcase111, Rightcase112, Rightcase113, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase115 : maxBlock inRight RightS3 [336,8328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase116 : maxBlock inRight RightS3 [8272,8328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
