import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness325 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],271),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],272),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],272),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],270),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],270),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],273),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],269),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],269),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],267),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],268),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],268),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],512),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],512),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],502),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf325 : Covers (run (localCut 325)) := by
  have hc : (run (localCut 325)).length = witness325.length ∧
      ((run (localCut 325)).zipWith check witness325).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf325
end ShanDenseSemantics.FanoMinus.M2434Census
