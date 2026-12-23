import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness333 : List (List Label × Nat) := [([4, 3, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],99),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],101),([4, 3, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],95),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],115),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf333 : Covers (run (localCut 333)) := by
  have hc : (run (localCut 333)).length = witness333.length ∧
      ((run (localCut 333)).zipWith check witness333).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf333
end ShanDenseSemantics.FanoMinus.M2424Census
