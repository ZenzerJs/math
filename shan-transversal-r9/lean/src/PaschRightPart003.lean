import PaschRightPart002

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase27 : maxBlock inRight RightS4 [8336,592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase28 : maxBlock inRight RightS3 [592,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [592,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [592,7,56,1792,6400,10752,13312] 656) = false := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [592,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [592,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [592,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [592,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase22, Rightcase23, Rightcase24, Rightcase25, Rightcase26, Rightcase27, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase29 : maxBlock inRight RightS4 [1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase30 : maxBlock inRight RightS4 [400,1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase31 : maxBlock inRight RightS4 [656,1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase32 : maxBlock inRight RightS4 [2192,1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase33 : maxBlock inRight RightS4 [4240,1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase34 : maxBlock inRight RightS4 [8336,1104,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase35 : maxBlock inRight RightS3 [1104,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [1104,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [1104,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [1104,7,56,1792,6400,10752,13312] 1168) = false := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [1104,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [1104,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [1104,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase29, Rightcase30, Rightcase31, Rightcase32, Rightcase33, Rightcase34, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
