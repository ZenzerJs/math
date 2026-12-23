import PaschProjLeft

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase0 : maxBlock inLeft LeftS5 [7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase1 : maxBlock inLeft LeftS5 [324,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase2 : maxBlock inLeft LeftS5 [580,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase3 : maxBlock inLeft LeftS5 [1092,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase4 : maxBlock inLeft LeftS5 [2116,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase5 : maxBlock inLeft LeftS5 [4164,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase6 : maxBlock inLeft LeftS5 [8260,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase7 : maxBlock inLeft LeftS4 [7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 324 && admissible 4 [7,56,1792,6400,10752,13312] 324) = true := by decide +kernel
  have h1 : (!false && inLeft 580 && admissible 4 [7,56,1792,6400,10752,13312] 580) = true := by decide +kernel
  have h2 : (!false && inLeft 1092 && admissible 4 [7,56,1792,6400,10752,13312] 1092) = true := by decide +kernel
  have h3 : (!false && inLeft 2116 && admissible 4 [7,56,1792,6400,10752,13312] 2116) = true := by decide +kernel
  have h4 : (!false && inLeft 4164 && admissible 4 [7,56,1792,6400,10752,13312] 4164) = true := by decide +kernel
  have h5 : (!false && inLeft 8260 && admissible 4 [7,56,1792,6400,10752,13312] 8260) = true := by decide +kernel
  rw [LeftS4, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase0, Leftcase1, Leftcase2, Leftcase3, Leftcase4, Leftcase5, Leftcase6, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase8 : maxBlock inLeft LeftS4 [386,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
