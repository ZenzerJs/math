import PaschLeftPart013

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase126 : maxBlock inLeft LeftS3 [4162,321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase127 : maxBlock inLeft LeftS3 [8258,321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase128 : maxBlock inLeft LeftS2 [321,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [321,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [321,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [321,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [321,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [321,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [321,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase122, Leftcase123, Leftcase124, Leftcase125, Leftcase126, Leftcase127, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase129 : maxBlock inLeft LeftS3 [641,321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase130 : maxBlock inLeft LeftS3 [578,641,321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase131 : maxBlock inLeft LeftS3 [4162,641,321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase132 : maxBlock inLeft LeftS2 [641,321,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [641,321,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase129, Leftcase130, Leftcase131, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase133 : maxBlock inLeft LeftS3 [1153,321,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase134 : maxBlock inLeft LeftS3 [1090,1153,321,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
