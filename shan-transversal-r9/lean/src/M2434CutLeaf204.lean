import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness204 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],481),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],482),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],483),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],479),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],480),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],480),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],476),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],477),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],475),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],475),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],478),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],512),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],513),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],511),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf204 : Covers (run (localCut 204)) := by
  have hc : (run (localCut 204)).length = witness204.length ∧
      ((run (localCut 204)).zipWith check witness204).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf204
end ShanDenseSemantics.FanoMinus.M2434Census
