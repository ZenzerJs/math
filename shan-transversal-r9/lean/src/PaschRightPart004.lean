import PaschRightPart003

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase36 : maxBlock inRight RightS4 [2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase37 : maxBlock inRight RightS4 [400,2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase38 : maxBlock inRight RightS4 [656,2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase39 : maxBlock inRight RightS4 [1168,2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase40 : maxBlock inRight RightS4 [4240,2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase41 : maxBlock inRight RightS4 [8336,2128,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase42 : maxBlock inRight RightS3 [2128,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [2128,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [2128,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [2128,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [2128,7,56,1792,6400,10752,13312] 2192) = false := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [2128,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [2128,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase36, Rightcase37, Rightcase38, Rightcase39, Rightcase40, Rightcase41, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase43 : maxBlock inRight RightS4 [4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase44 : maxBlock inRight RightS4 [400,4176,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
