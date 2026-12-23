import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness348 : List (List Label × Nat) := [([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 0, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],99),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],101),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],95),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 0, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],97),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],97),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],115),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],115),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf348 : Covers (run (localCut 348)) := by
  have hc : (run (localCut 348)).length = witness348.length ∧
      ((run (localCut 348)).zipWith check witness348).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf348
end ShanDenseSemantics.FanoMinus.M2424Census
