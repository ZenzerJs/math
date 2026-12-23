import PaschRightPart030

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase279 : maxBlock inRight RightS3 [1104,2184,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase280 : maxBlock inRight RightS3 [2128,2184,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase281 : maxBlock inRight RightS2 [2184,8264,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 592) = false := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 1104) = true := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 2128) = true := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 4176) = false := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [2184,8264,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase278, Rightcase279, Rightcase280, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase282 : maxBlock inRight RightS3 [4232,8264,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase283 : maxBlock inRight RightS3 [592,4232,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase284 : maxBlock inRight RightS3 [4176,4232,8264,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase285 : maxBlock inRight RightS2 [4232,8264,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 336 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 336) = false := by decide +kernel
  have h1 : (!false && inRight 592 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 592) = true := by decide +kernel
  have h2 : (!false && inRight 1104 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 1104) = false := by decide +kernel
  have h3 : (!false && inRight 2128 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 2128) = false := by decide +kernel
  have h4 : (!false && inRight 4176 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 4176) = true := by decide +kernel
  have h5 : (!false && inRight 8272 && admissible 4 [4232,8264,7,56,1792,6400,10752,13312] 8272) = false := by decide +kernel
  rw [RightS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase282, Rightcase283, Rightcase284, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase286 : maxBlock inRight RightS1 [8264,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 392 && admissible 4 [8264,7,56,1792,6400,10752,13312] 392) = true := by decide +kernel
  have h1 : (!false && inRight 648 && admissible 4 [8264,7,56,1792,6400,10752,13312] 648) = true := by decide +kernel
  have h2 : (!false && inRight 1160 && admissible 4 [8264,7,56,1792,6400,10752,13312] 1160) = true := by decide +kernel
  have h3 : (!false && inRight 2184 && admissible 4 [8264,7,56,1792,6400,10752,13312] 2184) = true := by decide +kernel
  have h4 : (!false && inRight 4232 && admissible 4 [8264,7,56,1792,6400,10752,13312] 4232) = true := by decide +kernel
  have h5 : (!false && inRight 8328 && admissible 4 [8264,7,56,1792,6400,10752,13312] 8328) = false := by decide +kernel
  rw [RightS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase268, Rightcase269, Rightcase273, Rightcase277, Rightcase281, Rightcase285, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase287 : maxBlock inRight RightS0 [7,56,1792,6400,10752,13312] = 4 := by
  have h0 : (!false && inRight 328 && admissible 4 [7,56,1792,6400,10752,13312] 328) = true := by decide +kernel
  have h1 : (!false && inRight 584 && admissible 4 [7,56,1792,6400,10752,13312] 584) = true := by decide +kernel
  have h2 : (!false && inRight 1096 && admissible 4 [7,56,1792,6400,10752,13312] 1096) = true := by decide +kernel
  have h3 : (!false && inRight 2120 && admissible 4 [7,56,1792,6400,10752,13312] 2120) = true := by decide +kernel
  have h4 : (!false && inRight 4168 && admissible 4 [7,56,1792,6400,10752,13312] 4168) = true := by decide +kernel
  have h5 : (!false && inRight 8264 && admissible 4 [7,56,1792,6400,10752,13312] 8264) = true := by decide +kernel
  rw [RightS0, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase118, Rightcase146, Rightcase174, Rightcase202, Rightcase230, Rightcase258, Rightcase286, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
