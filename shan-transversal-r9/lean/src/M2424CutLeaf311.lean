import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness311 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 0, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],99),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],101),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],95),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 0, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],97),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],97),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],115),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],115),([5, 3, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf311 : Covers (run (localCut 311)) := by
  have hc : (run (localCut 311)).length = witness311.length ∧
      ((run (localCut 311)).zipWith check witness311).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf311
end ShanDenseSemantics.FanoMinus.M2424Census
