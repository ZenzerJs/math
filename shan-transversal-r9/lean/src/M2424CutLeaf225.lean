import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness225 : List (List Label × Nat) := [([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],99),([2, 0, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],101),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],95),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],97),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],97),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],115),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],115),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf225 : Covers (run (localCut 225)) := by
  have hc : (run (localCut 225)).length = witness225.length ∧
      ((run (localCut 225)).zipWith check witness225).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf225
end ShanDenseSemantics.FanoMinus.M2424Census
