import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness169 : List (List Label × Nat) := [([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],244),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],243),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],245),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],246),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],247),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],248),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],238),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],239),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],240),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],241),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],242),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],499),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],506),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],510),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf169 : Covers (run (localCut 169)) := by
  have hc : (run (localCut 169)).length = witness169.length ∧
      ((run (localCut 169)).zipWith check witness169).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf169
end ShanDenseSemantics.FanoMinus.M2434Census
