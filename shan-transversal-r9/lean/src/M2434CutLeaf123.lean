import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness123 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],379),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],380),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],381),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],377),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],378),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],382),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],374),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],375),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],373),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],372),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],376),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],509),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],508),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf123 : Covers (run (localCut 123)) := by
  have hc : (run (localCut 123)).length = witness123.length ∧
      ((run (localCut 123)).zipWith check witness123).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf123
end ShanDenseSemantics.FanoMinus.M2434Census
