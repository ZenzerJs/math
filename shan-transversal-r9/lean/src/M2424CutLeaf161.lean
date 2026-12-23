import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness161 : List (List Label × Nat) := [([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],106),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],105),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],105),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],107),([2, 1, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],107),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],107),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],102),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],103),([2, 1, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],103),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],103),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],104),([2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],113),([2, 1, 0, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],115),([2, 1, 0, 5, 3, 4, 6, 7, 8, 9, 11, 10, 13, 12],115),([2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf161 : Covers (run (localCut 161)) := by
  have hc : (run (localCut 161)).length = witness161.length ∧
      ((run (localCut 161)).zipWith check witness161).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf161
end ShanDenseSemantics.FanoMinus.M2424Census
