import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness327 : List (List Label × Nat) := [([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],99),([3, 4, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],101),([3, 4, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],95),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],115),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf327 : Covers (run (localCut 327)) := by
  have hc : (run (localCut 327)).length = witness327.length ∧
      ((run (localCut 327)).zipWith check witness327).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf327
end ShanDenseSemantics.FanoMinus.M2424Census
