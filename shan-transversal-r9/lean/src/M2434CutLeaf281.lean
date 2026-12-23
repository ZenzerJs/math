import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness281 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],377),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],378),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],379),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],381),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],380),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],382),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],373),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],372),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],374),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],375),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],376),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],508),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],509),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],510),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf281 : Covers (run (localCut 281)) := by
  have hc : (run (localCut 281)).length = witness281.length ∧
      ((run (localCut 281)).zipWith check witness281).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf281
end ShanDenseSemantics.FanoMinus.M2434Census
