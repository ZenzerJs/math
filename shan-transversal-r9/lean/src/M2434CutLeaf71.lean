import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness71 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],358),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],359),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],360),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],361),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],361),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],362),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],354),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],355),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],356),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],356),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],357),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],498),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],499),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],499),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf71 : Covers (run (localCut 71)) := by
  have hc : (run (localCut 71)).length = witness71.length ∧
      ((run (localCut 71)).zipWith check witness71).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf71
end ShanDenseSemantics.FanoMinus.M2434Census
