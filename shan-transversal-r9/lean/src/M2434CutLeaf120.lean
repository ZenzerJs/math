import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness120 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],233),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],234),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],235),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],236),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],236),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],237),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],229),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],230),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],231),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],231),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],232),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],498),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],509),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],509),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf120 : Covers (run (localCut 120)) := by
  have hc : (run (localCut 120)).length = witness120.length ∧
      ((run (localCut 120)).zipWith check witness120).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf120
end ShanDenseSemantics.FanoMinus.M2434Census
