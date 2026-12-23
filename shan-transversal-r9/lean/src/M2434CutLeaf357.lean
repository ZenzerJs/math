import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness357 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],418),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],419),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],419),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],416),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],417),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],420),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],414),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],415),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],415),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],412),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],413),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],513),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],520),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],520),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf357 : Covers (run (localCut 357)) := by
  have hc : (run (localCut 357)).length = witness357.length ∧
      ((run (localCut 357)).zipWith check witness357).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf357
end ShanDenseSemantics.FanoMinus.M2434Census
