import M2523Prune0
import M2523Prune1
import M2523Prune2
import M2523Prune3
import M2523Prune4
import M2523Prune5
import M2523Prune6
import M2523Prune7
import M2523Prune8
import M2523Prune9
namespace ShanDenseSemantics.FanoMinus.M2523
open ShanDenseSearch
theorem reps_decomposition : reps = b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 ++ b6 ++ b7 ++ b8 ++ b9 := rfl
theorem active_exact : active = activeLiteral := by
  rw [active,reps_decomposition]
  simp only [List.filter_append,p0,p1,p2,p3,p4,p5,p6,p7,p8,p9]
  rfl
#print axioms active_exact
end ShanDenseSemantics.FanoMinus.M2523
