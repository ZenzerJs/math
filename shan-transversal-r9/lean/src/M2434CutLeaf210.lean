import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness210 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],481),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],483),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],482),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],479),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],480),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],480),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],476),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],477),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],475),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],475),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],478),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],512),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],513),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],511),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf210 : Covers (run (localCut 210)) := by
  have hc : (run (localCut 210)).length = witness210.length ∧
      ((run (localCut 210)).zipWith check witness210).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf210
end ShanDenseSemantics.FanoMinus.M2434Census
