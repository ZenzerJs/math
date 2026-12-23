import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness341 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],270),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],270),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],271),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],272),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],272),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],273),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],267),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],268),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],268),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],269),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],269),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],502),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],502),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],512),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf341 : Covers (run (localCut 341)) := by
  have hc : (run (localCut 341)).length = witness341.length ∧
      ((run (localCut 341)).zipWith check witness341).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf341
end ShanDenseSemantics.FanoMinus.M2434Census
