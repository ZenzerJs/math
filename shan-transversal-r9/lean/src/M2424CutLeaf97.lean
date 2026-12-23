import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness97 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],99),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],100),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],100),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],98),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],98),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],101),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],97),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],97),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],95),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],96),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],96),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],117),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],117),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],115),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf97 : Covers (run (localCut 97)) := by
  have hc : (run (localCut 97)).length = witness97.length ∧
      ((run (localCut 97)).zipWith check witness97).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf97
end ShanDenseSemantics.FanoMinus.M2424Census
