import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness294 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],245),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],247),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],246),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],244),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],243),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],248),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],240),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],241),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],238),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],239),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],242),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],506),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],510),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],499),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf294 : Covers (run (localCut 294)) := by
  have hc : (run (localCut 294)).length = witness294.length ∧
      ((run (localCut 294)).zipWith check witness294).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf294
end ShanDenseSemantics.FanoMinus.M2434Census
