import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness185 : List (List Label × Nat) := [([4, 5, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],100),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],100),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],99),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],98),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],98),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],101),([4, 5, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],97),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],97),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],96),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],96),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],95),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],117),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],117),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],115),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf185 : Covers (run (localCut 185)) := by
  have hc : (run (localCut 185)).length = witness185.length ∧
      ((run (localCut 185)).zipWith check witness185).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf185
end ShanDenseSemantics.FanoMinus.M2424Census
