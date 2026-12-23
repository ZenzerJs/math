import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness331 : List (List Label × Nat) := [([4, 3, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],99),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],101),([4, 3, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],95),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],96),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],115),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf331 : Covers (run (localCut 331)) := by
  have hc : (run (localCut 331)).length = witness331.length ∧
      ((run (localCut 331)).zipWith check witness331).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf331
end ShanDenseSemantics.FanoMinus.M2424Census
