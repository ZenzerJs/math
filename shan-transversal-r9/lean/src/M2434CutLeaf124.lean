import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness124 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],481),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],482),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],483),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],479),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],480),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],480),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],476),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],477),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],475),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],475),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],478),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],512),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],513),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],511),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf124 : Covers (run (localCut 124)) := by
  have hc : (run (localCut 124)).length = witness124.length ∧
      ((run (localCut 124)).zipWith check witness124).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf124
end ShanDenseSemantics.FanoMinus.M2434Census
