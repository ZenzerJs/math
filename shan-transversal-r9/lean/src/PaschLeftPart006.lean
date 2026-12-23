import PaschLeftPart005

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase54 : maxBlock inLeft LeftS4 [2178,8258,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase55 : maxBlock inLeft LeftS4 [4226,8258,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase56 : maxBlock inLeft LeftS3 [8258,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 386 && admissible 4 [8258,7,56,1792,6400,10752,13312] 386) = true := by decide +kernel
  have h1 : (!false && inLeft 642 && admissible 4 [8258,7,56,1792,6400,10752,13312] 642) = true := by decide +kernel
  have h2 : (!false && inLeft 1154 && admissible 4 [8258,7,56,1792,6400,10752,13312] 1154) = true := by decide +kernel
  have h3 : (!false && inLeft 2178 && admissible 4 [8258,7,56,1792,6400,10752,13312] 2178) = true := by decide +kernel
  have h4 : (!false && inLeft 4226 && admissible 4 [8258,7,56,1792,6400,10752,13312] 4226) = true := by decide +kernel
  have h5 : (!false && inLeft 8322 && admissible 4 [8258,7,56,1792,6400,10752,13312] 8322) = false := by decide +kernel
  rw [LeftS3, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase50, Leftcase51, Leftcase52, Leftcase53, Leftcase54, Leftcase55, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase57 : maxBlock inLeft LeftS2 [7,56,1792,6400,10752,13312] = 4 := by
  have h0 : (!false && inLeft 322 && admissible 4 [7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase14, Leftcase21, Leftcase28, Leftcase35, Leftcase42, Leftcase49, Leftcase56, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase58 : maxBlock inLeft LeftS4 [385,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase59 : maxBlock inLeft LeftS4 [642,385,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase60 : maxBlock inLeft LeftS4 [1154,385,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase61 : maxBlock inLeft LeftS4 [2178,385,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase62 : maxBlock inLeft LeftS4 [4226,385,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
