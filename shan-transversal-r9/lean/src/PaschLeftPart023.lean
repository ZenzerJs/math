import PaschLeftPart022

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase207 : maxBlock inLeft LeftS3 [322,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase208 : maxBlock inLeft LeftS3 [578,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase209 : maxBlock inLeft LeftS3 [1090,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase210 : maxBlock inLeft LeftS3 [4162,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase211 : maxBlock inLeft LeftS3 [8258,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase212 : maxBlock inLeft LeftS2 [2113,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [2113,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [2113,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [2113,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [2113,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [2113,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [2113,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase206, Leftcase207, Leftcase208, Leftcase209, Leftcase210, Leftcase211, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase213 : maxBlock inLeft LeftS3 [385,2113,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase214 : maxBlock inLeft LeftS3 [322,385,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase215 : maxBlock inLeft LeftS3 [8258,385,2113,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
