import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness302 : List (List Label × Nat) := [([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],107),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],107),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],107),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],105),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],106),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],105),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],103),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],103),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],103),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],102),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],104),([3, 5, 4, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],115),([5, 3, 4, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],115),([5, 4, 3, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],115),([5, 4, 3, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf302 : Covers (run (localCut 302)) := by
  have hc : (run (localCut 302)).length = witness302.length ∧
      ((run (localCut 302)).zipWith check witness302).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf302
end ShanDenseSemantics.FanoMinus.M2424Census
