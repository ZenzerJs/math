import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness326 : List (List Label × Nat) := [([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],99),([3, 4, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],98),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],98),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],101),([3, 4, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],96),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],95),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],96),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],115),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf326 : Covers (run (localCut 326)) := by
  have hc : (run (localCut 326)).length = witness326.length ∧
      ((run (localCut 326)).zipWith check witness326).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf326
end ShanDenseSemantics.FanoMinus.M2424Census
