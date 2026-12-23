import PaschRightPart018

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase171 : maxBlock inRight RightS3 [336,8328,584,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase172 : maxBlock inRight RightS3 [8272,8328,584,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase173 : maxBlock inRight RightS2 [8328,584,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 336) = true := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [8328,584,7,56,1792,6400,10752,13312] 8272) = true := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase170, Rightcase171, Rightcase172, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase174 : maxBlock inRight RightS1 [584,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 392 && admissible 4 [584,7,56,1792,6400,10752,13312] 392) = true := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [584,7,56,1792,6400,10752,13312] 648) = false := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [584,7,56,1792,6400,10752,13312] 1160) = true := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [584,7,56,1792,6400,10752,13312] 2184) = true := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [584,7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [584,7,56,1792,6400,10752,13312] 8328) = true := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase156, Rightcase160, Rightcase164, Rightcase168, Rightcase169, Rightcase173, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase175 : maxBlock inRight RightS4 [1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase176 : maxBlock inRight RightS4 [1168,1096,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase177 : maxBlock inRight RightS4 [2192,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase178 : maxBlock inRight RightS3 [1096,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [1096,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [1096,7,56,1792,6400,10752,13312] 656) = false := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [1096,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [1096,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [1096,7,56,1792,6400,10752,13312] 4240) = false := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [1096,7,56,1792,6400,10752,13312] 8336) = false := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase175, Rightcase176, Rightcase177, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase179 : maxBlock inRight RightS3 [336,1096,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
