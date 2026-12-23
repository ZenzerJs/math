import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness93 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],479),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],480),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],480),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],481),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],483),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],482),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],475),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],475),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],476),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],477),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],478),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],511),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],511),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],512),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf93 : Covers (run (localCut 93)) := by
  have hc : (run (localCut 93)).length = witness93.length ∧
      ((run (localCut 93)).zipWith check witness93).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf93
end ShanDenseSemantics.FanoMinus.M2434Census
