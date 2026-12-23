import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness314 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],418),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],419),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],419),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],416),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],417),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],420),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],414),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],415),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],415),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],412),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],413),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],513),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],520),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],520),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf314 : Covers (run (localCut 314)) := by
  have hc : (run (localCut 314)).length = witness314.length ∧
      ((run (localCut 314)).zipWith check witness314).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf314
end ShanDenseSemantics.FanoMinus.M2434Census
