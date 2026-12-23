import PaschLeftPart016

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase153 : maxBlock inLeft LeftS3 [2114,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase154 : maxBlock inLeft LeftS3 [4162,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase155 : maxBlock inLeft LeftS3 [8258,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase156 : maxBlock inLeft LeftS2 [577,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [577,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [577,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [577,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [577,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [577,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [577,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase150, Leftcase151, Leftcase152, Leftcase153, Leftcase154, Leftcase155, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase157 : maxBlock inLeft LeftS3 [385,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase158 : maxBlock inLeft LeftS3 [322,385,577,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase159 : maxBlock inLeft LeftS3 [8258,385,577,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase160 : maxBlock inLeft LeftS2 [385,577,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [385,577,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase157, Leftcase158, Leftcase159, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase161 : maxBlock inLeft LeftS3 [1153,577,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
