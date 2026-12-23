import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness152 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],263),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],265),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],264),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],262),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],262),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],266),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],260),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],258),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],259),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],259),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],261),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],498),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],501),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],501),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf152 : Covers (run (localCut 152)) := by
  have hc : (run (localCut 152)).length = witness152.length ∧
      ((run (localCut 152)).zipWith check witness152).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf152
end ShanDenseSemantics.FanoMinus.M2434Census
