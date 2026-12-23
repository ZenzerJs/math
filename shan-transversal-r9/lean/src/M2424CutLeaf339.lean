import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness339 : List (List Label × Nat) := [([4, 5, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],99),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],101),([4, 5, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],95),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],115),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf339 : Covers (run (localCut 339)) := by
  have hc : (run (localCut 339)).length = witness339.length ∧
      ((run (localCut 339)).zipWith check witness339).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf339
end ShanDenseSemantics.FanoMinus.M2424Census
