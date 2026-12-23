import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness166 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],379),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],381),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],380),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],377),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],378),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],382),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],374),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],375),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],373),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],372),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],376),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],509),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],510),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],508),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf166 : Covers (run (localCut 166)) := by
  have hc : (run (localCut 166)).length = witness166.length ∧
      ((run (localCut 166)).zipWith check witness166).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf166
end ShanDenseSemantics.FanoMinus.M2434Census
