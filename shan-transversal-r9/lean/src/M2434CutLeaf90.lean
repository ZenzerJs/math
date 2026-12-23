import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness90 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],377),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],378),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],379),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],381),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],380),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],382),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],373),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],372),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],374),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],375),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],376),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],508),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],509),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],510),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf90 : Covers (run (localCut 90)) := by
  have hc : (run (localCut 90)).length = witness90.length ∧
      ((run (localCut 90)).zipWith check witness90).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf90
end ShanDenseSemantics.FanoMinus.M2434Census
