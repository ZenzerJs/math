import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness298 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],262),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],262),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],263),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],265),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],264),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],266),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],258),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],259),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],259),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],260),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],261),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],501),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],501),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],498),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf298 : Covers (run (localCut 298)) := by
  have hc : (run (localCut 298)).length = witness298.length ∧
      ((run (localCut 298)).zipWith check witness298).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf298
end ShanDenseSemantics.FanoMinus.M2434Census
