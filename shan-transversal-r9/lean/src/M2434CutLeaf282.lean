import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness282 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],235),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],236),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],236),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],234),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],233),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],237),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],231),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],231),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],229),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],230),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],232),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],509),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],509),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],498),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf282 : Covers (run (localCut 282)) := by
  have hc : (run (localCut 282)).length = witness282.length ∧
      ((run (localCut 282)).zipWith check witness282).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf282
end ShanDenseSemantics.FanoMinus.M2434Census
