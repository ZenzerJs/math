import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness112 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],105),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],105),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],106),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],107),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],107),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],107),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],102),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],103),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],103),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],103),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],104),([1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],113),([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],115),([1, 0, 2, 5, 3, 4, 6, 7, 8, 9, 11, 10, 13, 12],115),([1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf112 : Covers (run (localCut 112)) := by
  have hc : (run (localCut 112)).length = witness112.length ∧
      ((run (localCut 112)).zipWith check witness112).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf112
end ShanDenseSemantics.FanoMinus.M2424Census
