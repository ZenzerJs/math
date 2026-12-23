import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness209 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],379),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],381),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],380),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],377),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],378),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],382),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],374),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],375),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],373),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],372),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],376),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],509),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],510),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],508),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf209 : Covers (run (localCut 209)) := by
  have hc : (run (localCut 209)).length = witness209.length ∧
      ((run (localCut 209)).zipWith check witness209).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf209
end ShanDenseSemantics.FanoMinus.M2434Census
