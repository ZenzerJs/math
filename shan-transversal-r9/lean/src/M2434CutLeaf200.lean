import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness200 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],233),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],234),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],235),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],236),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],236),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],237),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],229),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],230),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],231),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],231),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],232),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],498),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],509),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],509),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf200 : Covers (run (localCut 200)) := by
  have hc : (run (localCut 200)).length = witness200.length ∧
      ((run (localCut 200)).zipWith check witness200).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf200
end ShanDenseSemantics.FanoMinus.M2434Census
