import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness167 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],481),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],483),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],482),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],479),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],480),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],480),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],476),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],477),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],475),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],475),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],478),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],512),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],513),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],511),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf167 : Covers (run (localCut 167)) := by
  have hc : (run (localCut 167)).length = witness167.length ∧
      ((run (localCut 167)).zipWith check witness167).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf167
end ShanDenseSemantics.FanoMinus.M2434Census
