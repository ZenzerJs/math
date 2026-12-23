import PaschLeftPart030

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem Leftcase279 : maxBlock inLeft LeftS3 [1090,2177,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase280 : maxBlock inLeft LeftS3 [2114,2177,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase281 : maxBlock inLeft LeftS2 [2177,8257,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 578) = false := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 1090) = true := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 2114) = true := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 4162) = false := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [2177,8257,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase278, Leftcase279, Leftcase280, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase282 : maxBlock inLeft LeftS3 [4225,8257,7,56,1792,6400,10752,13312] = 2 := by
  decide +kernel
theorem Leftcase283 : maxBlock inLeft LeftS3 [578,4225,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase284 : maxBlock inLeft LeftS3 [4162,4225,8257,7,56,1792,6400,10752,13312] = 1 := by
  decide +kernel
theorem Leftcase285 : maxBlock inLeft LeftS2 [4225,8257,7,56,1792,6400,10752,13312] = 2 := by
  have h0 : (!false && inLeft 322 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 322) = false := by decide +kernel
  have h1 : (!false && inLeft 578 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 578) = true := by decide +kernel
  have h2 : (!false && inLeft 1090 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 1090) = false := by decide +kernel
  have h3 : (!false && inLeft 2114 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 2114) = false := by decide +kernel
  have h4 : (!false && inLeft 4162 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 4162) = true := by decide +kernel
  have h5 : (!false && inLeft 8258 && admissible 4 [4225,8257,7,56,1792,6400,10752,13312] 8258) = false := by decide +kernel
  rw [LeftS2, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase282, Leftcase283, Leftcase284, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase286 : maxBlock inLeft LeftS1 [8257,7,56,1792,6400,10752,13312] = 3 := by
  have h0 : (!false && inLeft 385 && admissible 4 [8257,7,56,1792,6400,10752,13312] 385) = true := by decide +kernel
  have h1 : (!false && inLeft 641 && admissible 4 [8257,7,56,1792,6400,10752,13312] 641) = true := by decide +kernel
  have h2 : (!false && inLeft 1153 && admissible 4 [8257,7,56,1792,6400,10752,13312] 1153) = true := by decide +kernel
  have h3 : (!false && inLeft 2177 && admissible 4 [8257,7,56,1792,6400,10752,13312] 2177) = true := by decide +kernel
  have h4 : (!false && inLeft 4225 && admissible 4 [8257,7,56,1792,6400,10752,13312] 4225) = true := by decide +kernel
  have h5 : (!false && inLeft 8321 && admissible 4 [8257,7,56,1792,6400,10752,13312] 8321) = false := by decide +kernel
  rw [LeftS1, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase268, Leftcase269, Leftcase273, Leftcase277, Leftcase281, Leftcase285, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
theorem Leftcase287 : maxBlock inLeft LeftS0 [7,56,1792,6400,10752,13312] = 4 := by
  have h0 : (!false && inLeft 321 && admissible 4 [7,56,1792,6400,10752,13312] 321) = true := by decide +kernel
  have h1 : (!false && inLeft 577 && admissible 4 [7,56,1792,6400,10752,13312] 577) = true := by decide +kernel
  have h2 : (!false && inLeft 1089 && admissible 4 [7,56,1792,6400,10752,13312] 1089) = true := by decide +kernel
  have h3 : (!false && inLeft 2113 && admissible 4 [7,56,1792,6400,10752,13312] 2113) = true := by decide +kernel
  have h4 : (!false && inLeft 4161 && admissible 4 [7,56,1792,6400,10752,13312] 4161) = true := by decide +kernel
  have h5 : (!false && inLeft 8257 && admissible 4 [7,56,1792,6400,10752,13312] 8257) = true := by decide +kernel
  rw [LeftS0, maxBlock]
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, h0, h1, h2, h3, h4, h5, Leftcase118, Leftcase146, Leftcase174, Leftcase202, Leftcase230, Leftcase258, Leftcase286, Bool.false_eq_true, reduceCtorEq, ↓reduceIte] <;> decide +kernel
end ShanDenseSemantics.Pasch25U2W0Audit
