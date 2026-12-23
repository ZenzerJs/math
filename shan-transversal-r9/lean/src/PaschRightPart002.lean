import PaschRightPart001

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Rightcase18 : maxBlock inRight RightS4 [2192,336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase19 : maxBlock inRight RightS4 [4240,336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase20 : maxBlock inRight RightS4 [8336,336,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase21 : maxBlock inRight RightS3 [336,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inRight 400 && admissible 4 [336,7,56,1792,6400,10752,13312] 400) = false := by decide +kernel
  have h1 : (!false && inRight 656 && admissible 4 [336,7,56,1792,6400,10752,13312] 656) = true := by decide +kernel
  have h2 : (!false && inRight 1168 && admissible 4 [336,7,56,1792,6400,10752,13312] 1168) = true := by decide +kernel
  have h3 : (!false && inRight 2192 && admissible 4 [336,7,56,1792,6400,10752,13312] 2192) = true := by decide +kernel
  have h4 : (!false && inRight 4240 && admissible 4 [336,7,56,1792,6400,10752,13312] 4240) = true := by decide +kernel
  have h5 : (!false && inRight 8336 && admissible 4 [336,7,56,1792,6400,10752,13312] 8336) = true := by decide +kernel
  rw [RightS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Rightcase15, Rightcase16, Rightcase17, Rightcase18, Rightcase19, Rightcase20, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Rightcase22 : maxBlock inRight RightS4 [592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase23 : maxBlock inRight RightS4 [400,592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase24 : maxBlock inRight RightS4 [1168,592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase25 : maxBlock inRight RightS4 [2192,592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Rightcase26 : maxBlock inRight RightS4 [4240,592,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
