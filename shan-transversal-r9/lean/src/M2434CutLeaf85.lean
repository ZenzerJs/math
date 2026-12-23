import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness85 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],235),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],236),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],236),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],233),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],234),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],237),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],231),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],231),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],229),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],230),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],232),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],509),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],509),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],498),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf85 : Covers (run (localCut 85)) := by
  have hc : (run (localCut 85)).length = witness85.length ∧
      ((run (localCut 85)).zipWith check witness85).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf85
end ShanDenseSemantics.FanoMinus.M2434Census
