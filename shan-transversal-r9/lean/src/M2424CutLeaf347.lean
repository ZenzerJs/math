import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness347 : List (List Label × Nat) := [([0, 1, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],98),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],100),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],99),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],100),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],101),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],95),([0, 1, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],96),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],97),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],97),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],115),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],115),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],117),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf347 : Covers (run (localCut 347)) := by
  have hc : (run (localCut 347)).length = witness347.length ∧
      ((run (localCut 347)).zipWith check witness347).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf347
end ShanDenseSemantics.FanoMinus.M2424Census
