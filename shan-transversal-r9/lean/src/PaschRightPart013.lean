import PaschRightPart012

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase117 : maxBlock inRight RightS2 [8328,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 336 && admissible 4 [8328,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [8328,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [8328,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [8328,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [8328,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [8328,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase114, Rightcase115, Rightcase116, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase118 : maxBlock inRight RightS1 [7,56,1792,6400,10752,13312] = 4 := by
  have h0 : (!false && inRight 392 && admissible 4 [7,56,1792,6400,10752,13312] 392) = true := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [7,56,1792,6400,10752,13312] 648) = true := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [7,56,1792,6400,10752,13312] 1160) = true := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [7,56,1792,6400,10752,13312] 2184) = true := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [7,56,1792,6400,10752,13312] 8328) = true := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase57, Rightcase67, Rightcase77, Rightcase87, Rightcase97, Rightcase107, Rightcase117, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase119 : maxBlock inRight RightS4 [328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase120 : maxBlock inRight RightS4 [400,328,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase121 : maxBlock inRight RightS4 [8336,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase122 : maxBlock inRight RightS3 [328,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [328,7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [328,7,56,1792,6400,10752,13312] 656) = false := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [328,7,56,1792,6400,10752,13312] 1168) = false := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [328,7,56,1792,6400,10752,13312] 2192) = false := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [328,7,56,1792,6400,10752,13312] 4240) = false := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [328,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase119, Rightcase120, Rightcase121, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase123 : maxBlock inRight RightS3 [592,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase124 : maxBlock inRight RightS3 [1104,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase125 : maxBlock inRight RightS3 [2128,328,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
