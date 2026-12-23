import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness141 : List (List Label × Nat) := [([4, 3, 5, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],100),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],99),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],100),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],98),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],98),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],101),([4, 3, 5, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],97),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],97),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],96),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],95),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],96),([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],117),([2, 1, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],115),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf141 : Covers (run (localCut 141)) := by
  have hc : (run (localCut 141)).length = witness141.length ∧
      ((run (localCut 141)).zipWith check witness141).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf141
end ShanDenseSemantics.FanoMinus.M2424Census
