import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness202 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],379),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],380),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],381),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],377),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],378),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],382),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],374),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],375),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],372),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],373),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],376),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],509),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],510),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],508),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf202 : Covers (run (localCut 202)) := by
  have hc : (run (localCut 202)).length = witness202.length ∧
      ((run (localCut 202)).zipWith check witness202).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf202
end ShanDenseSemantics.FanoMinus.M2434Census
