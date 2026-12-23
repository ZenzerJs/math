import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness99 : List (List Label × Nat) := [([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],99),([3, 4, 5, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],100),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],100),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],98),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],98),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],101),([3, 4, 5, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],97),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],97),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],96),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],96),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],95),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],117),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],117),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],115),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf99 : Covers (run (localCut 99)) := by
  have hc : (run (localCut 99)).length = witness99.length ∧
      ((run (localCut 99)).zipWith check witness99).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf99
end ShanDenseSemantics.FanoMinus.M2424Census
