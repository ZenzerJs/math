import PaschLeftPart019

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase180 : maxBlock inLeft LeftS3 [578,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase181 : maxBlock inLeft LeftS3 [2114,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase182 : maxBlock inLeft LeftS3 [4162,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase183 : maxBlock inLeft LeftS3 [8258,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase184 : maxBlock inLeft LeftS2 [1089,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 322 && admissible 4 [1089,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [1089,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [1089,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [1089,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [1089,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [1089,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase178, Leftcase179, Leftcase180, Leftcase181, Leftcase182, Leftcase183, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase185 : maxBlock inLeft LeftS3 [385,1089,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase186 : maxBlock inLeft LeftS3 [322,385,1089,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase187 : maxBlock inLeft LeftS3 [8258,385,1089,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase188 : maxBlock inLeft LeftS2 [385,1089,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 322) = true := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [385,1089,7,56,1792,6400,10752,13312] 8258) = true := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase185, Leftcase186, Leftcase187, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
