import M2422Prune0
import M2422Prune1
import M2422Prune2
import M2422Prune3
namespace ShanDenseSemantics.FanoMinus.M2422
open ShanDenseSearch
theorem reps_decomposition : reps = b0 ++ b1 ++ b2 ++ b3 := rfl
theorem active_exact : active = activeLiteral := by
  rw [active,reps_decomposition]
  simp only [List.filter_append,p0,p1,p2,p3]
  rfl
#print axioms active_exact
end ShanDenseSemantics.FanoMinus.M2422
