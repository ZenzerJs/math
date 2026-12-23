import PaschLeftPart000

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase9 : maxBlock inLeft LeftS4 [642,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase10 : maxBlock inLeft LeftS4 [1154,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase11 : maxBlock inLeft LeftS4 [2178,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase12 : maxBlock inLeft LeftS4 [4226,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase13 : maxBlock inLeft LeftS4 [8322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase14 : maxBlock inLeft LeftS3 [7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [7,56,1792,6400,10752,13312] 8322) = true := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase7, Leftcase8, Leftcase9, Leftcase10, Leftcase11, Leftcase12, Leftcase13, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase15 : maxBlock inLeft LeftS4 [322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase16 : maxBlock inLeft LeftS4 [642,322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase17 : maxBlock inLeft LeftS4 [1154,322,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
