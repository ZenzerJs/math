import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness268 : List (List Label × Nat) := [([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],99),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],101),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],95),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],97),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],97),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],115),([2, 1, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],115),([5, 3, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf268 : Covers (run (localCut 268)) := by
  have hc : (run (localCut 268)).length = witness268.length ∧
      ((run (localCut 268)).zipWith check witness268).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf268
end ShanDenseSemantics.FanoMinus.M2424Census
