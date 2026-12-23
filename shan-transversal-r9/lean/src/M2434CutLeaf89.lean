import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness89 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],377),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],378),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],379),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],381),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],380),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],382),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],372),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],373),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],374),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],375),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],376),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],508),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],509),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],510),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf89 : Covers (run (localCut 89)) := by
  have hc : (run (localCut 89)).length = witness89.length ∧
      ((run (localCut 89)).zipWith check witness89).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf89
end ShanDenseSemantics.FanoMinus.M2434Census
