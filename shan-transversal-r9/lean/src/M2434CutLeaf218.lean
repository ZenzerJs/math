import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness218 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],262),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],262),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],263),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],265),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],264),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],266),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],258),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],259),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],259),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],260),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],261),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],501),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],501),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],498),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf218 : Covers (run (localCut 218)) := by
  have hc : (run (localCut 218)).length = witness218.length ∧
      ((run (localCut 218)).zipWith check witness218).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf218
end ShanDenseSemantics.FanoMinus.M2434Census
