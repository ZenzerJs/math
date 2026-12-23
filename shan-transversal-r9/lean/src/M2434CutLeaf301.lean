import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness301 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],360),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],361),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],361),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],358),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],359),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],362),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],355),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],356),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],356),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],354),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],357),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],498),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],499),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],499),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf301 : Covers (run (localCut 301)) := by
  have hc : (run (localCut 301)).length = witness301.length ∧
      ((run (localCut 301)).zipWith check witness301).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf301
end ShanDenseSemantics.FanoMinus.M2434Census
