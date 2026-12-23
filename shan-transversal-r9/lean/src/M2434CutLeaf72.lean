import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness72 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],263),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],265),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],264),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],262),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],262),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],266),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],260),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],258),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],259),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],259),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],261),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],498),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],501),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],501),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf72 : Covers (run (localCut 72)) := by
  have hc : (run (localCut 72)).length = witness72.length ∧
      ((run (localCut 72)).zipWith check witness72).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf72
end ShanDenseSemantics.FanoMinus.M2434Census
