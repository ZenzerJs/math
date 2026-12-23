import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness288 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],245),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],246),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],247),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],244),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],243),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],248),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],240),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],241),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],238),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],239),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],242),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],506),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],510),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],499),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf288 : Covers (run (localCut 288)) := by
  have hc : (run (localCut 288)).length = witness288.length ∧
      ((run (localCut 288)).zipWith check witness288).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf288
end ShanDenseSemantics.FanoMinus.M2434Census
