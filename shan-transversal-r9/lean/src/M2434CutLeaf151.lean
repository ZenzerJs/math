import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness151 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],358),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],359),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],360),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],361),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],361),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],362),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],354),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],355),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],356),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],356),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],357),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],498),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 13, 12],499),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],499),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf151 : Covers (run (localCut 151)) := by
  have hc : (run (localCut 151)).length = witness151.length ∧
      ((run (localCut 151)).zipWith check witness151).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf151
end ShanDenseSemantics.FanoMinus.M2434Census
