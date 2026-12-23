import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness330 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],416),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],417),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],418),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],419),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],419),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],420),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],412),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],413),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],414),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],415),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],415),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],500),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],513),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],520),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf330 : Covers (run (localCut 330)) := by
  have hc : (run (localCut 330)).length = witness330.length ∧
      ((run (localCut 330)).zipWith check witness330).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf330
end ShanDenseSemantics.FanoMinus.M2434Census
