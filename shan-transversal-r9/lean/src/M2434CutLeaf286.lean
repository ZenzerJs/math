import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness286 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],243),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],244),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],245),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],247),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],246),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],248),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],238),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],239),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],240),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],241),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],242),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],499),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],506),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],510),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf286 : Covers (run (localCut 286)) := by
  have hc : (run (localCut 286)).length = witness286.length ∧
      ((run (localCut 286)).zipWith check witness286).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf286
end ShanDenseSemantics.FanoMinus.M2434Census
