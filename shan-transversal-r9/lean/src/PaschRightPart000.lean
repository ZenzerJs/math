import PaschProjRight

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase0 : maxBlock inRight RightS5 [7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase1 : maxBlock inRight RightS5 [352,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase2 : maxBlock inRight RightS5 [608,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase3 : maxBlock inRight RightS5 [1120,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase4 : maxBlock inRight RightS5 [2144,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase5 : maxBlock inRight RightS5 [4192,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase6 : maxBlock inRight RightS5 [8288,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Rightcase7 : maxBlock inRight RightS4 [7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inRight 352 && admissible 4 [7,56,1792,6400,10752,13312] 352) = true := by decide +kernel
  have h1 : (!false && inRight 608 && admissible 4 [7,56,1792,6400,10752,13312] 608) = true := by decide +kernel
  have h2 : (!false && inRight 1120 && admissible 4 [7,56,1792,6400,10752,13312] 1120) = true := by decide +kernel
  have h3 : (!false && inRight 2144 && admissible 4 [7,56,1792,6400,10752,13312] 2144) = true := by decide +kernel
  have h4 : (!false && inRight 4192 && admissible 4 [7,56,1792,6400,10752,13312] 4192) = true := by decide +kernel
  have h5 : (!false && inRight 8288 && admissible 4 [7,56,1792,6400,10752,13312] 8288) = true := by decide +kernel
  rw [RightS4, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase0, Rightcase1, Rightcase2, Rightcase3, Rightcase4, Rightcase5, Rightcase6, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase8 : maxBlock inRight RightS4 [400,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
