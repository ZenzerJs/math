import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness97 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],271),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],272),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],272),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],270),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],270),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],273),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],269),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],269),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],267),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],268),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],268),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],512),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],512),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],502),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf97 : Covers (run (localCut 97)) := by
  have hc : (run (localCut 97)).length = witness97.length ∧
      ((run (localCut 97)).zipWith check witness97).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf97
end ShanDenseSemantics.FanoMinus.M2434Census
