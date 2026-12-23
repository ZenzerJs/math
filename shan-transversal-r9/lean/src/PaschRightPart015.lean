import PaschRightPart014

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase135 : maxBlock inRight RightS3 [2128,1160,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase136 : maxBlock inRight RightS2 [1160,328,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [1160,328,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase133, Rightcase134, Rightcase135, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase137 : maxBlock inRight RightS3 [2184,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase138 : maxBlock inRight RightS3 [1104,2184,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase139 : maxBlock inRight RightS3 [2128,2184,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase140 : maxBlock inRight RightS2 [2184,328,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [2184,328,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase137, Rightcase138, Rightcase139, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase141 : maxBlock inRight RightS3 [4232,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase142 : maxBlock inRight RightS3 [592,4232,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase143 : maxBlock inRight RightS3 [4176,4232,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
