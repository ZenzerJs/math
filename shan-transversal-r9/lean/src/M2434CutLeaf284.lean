import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness284 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],479),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],480),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],480),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],481),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],483),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],482),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],475),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],475),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],476),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],477),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],478),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],511),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],511),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],512),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf284 : Covers (run (localCut 284)) := by
  have hc : (run (localCut 284)).length = witness284.length ∧
      ((run (localCut 284)).zipWith check witness284).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf284
end ShanDenseSemantics.FanoMinus.M2434Census
