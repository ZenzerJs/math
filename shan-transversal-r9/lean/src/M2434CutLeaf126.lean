import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness126 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],243),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],244),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],245),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],246),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],247),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],248),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],238),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],239),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],240),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],241),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],242),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],499),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],506),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],510),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf126 : Covers (run (localCut 126)) := by
  have hc : (run (localCut 126)).length = witness126.length ∧
      ((run (localCut 126)).zipWith check witness126).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf126
end ShanDenseSemantics.FanoMinus.M2434Census
