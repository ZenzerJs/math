import PaschRightPart015

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase144 : maxBlock inRight RightS2 [4232,328,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4232,328,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase141, Rightcase142, Rightcase143, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase145 : maxBlock inRight RightS2 [8328,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase146 : maxBlock inRight RightS1 [328,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 392 && admissible 4 [328,7,56,1792,6400,10752,13312] 392) = false := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [328,7,56,1792,6400,10752,13312] 648) = true := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [328,7,56,1792,6400,10752,13312] 1160) = true := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [328,7,56,1792,6400,10752,13312] 2184) = true := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [328,7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [328,7,56,1792,6400,10752,13312] 8328) = true := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase128, Rightcase132, Rightcase136, Rightcase140, Rightcase144, Rightcase145, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase147 : maxBlock inRight RightS4 [584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase148 : maxBlock inRight RightS4 [656,584,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase149 : maxBlock inRight RightS4 [4240,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase150 : maxBlock inRight RightS3 [584,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [584,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [584,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [584,7,56,1792,6400,10752,13312] 1168) = false := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [584,7,56,1792,6400,10752,13312] 2192) = false := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [584,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [584,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase147, Rightcase148, Rightcase149, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase151 : maxBlock inRight RightS3 [336,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase152 : maxBlock inRight RightS3 [1104,584,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
