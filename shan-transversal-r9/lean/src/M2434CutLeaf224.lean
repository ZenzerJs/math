import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness224 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],270),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],270),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],271),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],272),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],272),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],273),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],267),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],268),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],268),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],269),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],269),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],502),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],502),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],512),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],512)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf224 : Covers (run (localCut 224)) := by
  have hc : (run (localCut 224)).length = witness224.length ∧
      ((run (localCut 224)).zipWith check witness224).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf224
end ShanDenseSemantics.FanoMinus.M2434Census
