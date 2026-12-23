import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness208 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],379),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],381),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],380),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],377),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],378),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],382),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],374),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],375),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],372),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],373),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],376),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],509),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],510),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],508),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf208 : Covers (run (localCut 208)) := by
  have hc : (run (localCut 208)).length = witness208.length ∧
      ((run (localCut 208)).zipWith check witness208).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf208
end ShanDenseSemantics.FanoMinus.M2434Census
