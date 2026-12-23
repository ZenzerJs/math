import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness139 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],416),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],417),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],418),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],419),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],419),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],420),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],412),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],413),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],414),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],415),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],415),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],500),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],513),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],520),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf139 : Covers (run (localCut 139)) := by
  have hc : (run (localCut 139)).length = witness139.length ∧
      ((run (localCut 139)).zipWith check witness139).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf139
end ShanDenseSemantics.FanoMinus.M2434Census
