import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness354 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],98),([2, 0, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],100),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],99),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],101),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],95),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],96),([2, 0, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],97),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],97),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],115),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],115),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 3, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf354 : Covers (run (localCut 354)) := by
  have hc : (run (localCut 354)).length = witness354.length ∧
      ((run (localCut 354)).zipWith check witness354).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf354
end ShanDenseSemantics.FanoMinus.M2424Census
