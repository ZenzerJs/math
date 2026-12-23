import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness128 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],245),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],246),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],247),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],243),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],244),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],248),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],240),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],241),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],238),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],239),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],242),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],506),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],499),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf128 : Covers (run (localCut 128)) := by
  have hc : (run (localCut 128)).length = witness128.length ∧
      ((run (localCut 128)).zipWith check witness128).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf128
end ShanDenseSemantics.FanoMinus.M2434Census
