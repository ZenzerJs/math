import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness349 : List (List Label × Nat) := [([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 1, 0, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],99),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],101),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],95),([2, 1, 0, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],97),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],97),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],115),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],115),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf349 : Covers (run (localCut 349)) := by
  have hc : (run (localCut 349)).length = witness349.length ∧
      ((run (localCut 349)).zipWith check witness349).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf349
end ShanDenseSemantics.FanoMinus.M2424Census
