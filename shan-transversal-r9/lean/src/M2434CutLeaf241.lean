import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness241 : List (List Label × Nat) := [([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],479),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],480),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],480),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],481),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],482),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],483),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],475),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],475),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],476),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],477),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],478),([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],511),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],511),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],512),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf241 : Covers (run (localCut 241)) := by
  have hc : (run (localCut 241)).length = witness241.length ∧
      ((run (localCut 241)).zipWith check witness241).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf241
end ShanDenseSemantics.FanoMinus.M2434Census
