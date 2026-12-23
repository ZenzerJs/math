import PaschRightPart000

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase9 : maxBlock inRight RightS4 [656,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase10 : maxBlock inRight RightS4 [1168,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase11 : maxBlock inRight RightS4 [2192,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase12 : maxBlock inRight RightS4 [4240,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase13 : maxBlock inRight RightS4 [8336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase14 : maxBlock inRight RightS3 [7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [7,56,1792,6400,10752,13312] 400) = true := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase7, Rightcase8, Rightcase9, Rightcase10, Rightcase11, Rightcase12, Rightcase13, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase15 : maxBlock inRight RightS4 [336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase16 : maxBlock inRight RightS4 [656,336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase17 : maxBlock inRight RightS4 [1168,336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
