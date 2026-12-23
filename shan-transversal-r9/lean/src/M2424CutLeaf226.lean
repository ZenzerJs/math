import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness226 : List (List Label × Nat) := [([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],98),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],99),([2, 1, 0, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],100),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],101),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],96),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],95),([2, 1, 0, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],97),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],97),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],115),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],115),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf226 : Covers (run (localCut 226)) := by
  have hc : (run (localCut 226)).length = witness226.length ∧
      ((run (localCut 226)).zipWith check witness226).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf226
end ShanDenseSemantics.FanoMinus.M2424Census
