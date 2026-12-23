import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness215 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],360),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],361),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],361),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],358),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],359),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],362),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],355),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],356),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],356),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],354),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],357),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],498),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],499),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],499),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf215 : Covers (run (localCut 215)) := by
  have hc : (run (localCut 215)).length = witness215.length ∧
      ((run (localCut 215)).zipWith check witness215).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf215
end ShanDenseSemantics.FanoMinus.M2434Census
