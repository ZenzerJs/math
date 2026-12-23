import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness337 : List (List Label × Nat) := [([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],100),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],99),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],98),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],101),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],97),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],95),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],96),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],96),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],117),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],115),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf337 : Covers (run (localCut 337)) := by
  have hc : (run (localCut 337)).length = witness337.length ∧
      ((run (localCut 337)).zipWith check witness337).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf337
end ShanDenseSemantics.FanoMinus.M2424Census
