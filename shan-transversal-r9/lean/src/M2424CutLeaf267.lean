import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness267 : List (List Label × Nat) := [([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([0, 2, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],100),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],99),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],100),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],101),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],95),([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([0, 2, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],97),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],97),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],115),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],115),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],117),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf267 : Covers (run (localCut 267)) := by
  have hc : (run (localCut 267)).length = witness267.length ∧
      ((run (localCut 267)).zipWith check witness267).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf267
end ShanDenseSemantics.FanoMinus.M2424Census
