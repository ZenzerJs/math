import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness163 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],234),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],233),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],235),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],236),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],236),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],237),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],229),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],230),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],231),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],231),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],232),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],498),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],509),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],509),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf163 : Covers (run (localCut 163)) := by
  have hc : (run (localCut 163)).length = witness163.length ∧
      ((run (localCut 163)).zipWith check witness163).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf163
end ShanDenseSemantics.FanoMinus.M2434Census
