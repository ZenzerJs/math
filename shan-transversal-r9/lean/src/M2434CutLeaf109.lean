import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness109 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],263),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],264),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],265),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],262),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],262),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],266),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],260),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],258),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],259),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],259),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],261),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],498),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],501),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],501),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],502)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf109 : Covers (run (localCut 109)) := by
  have hc : (run (localCut 109)).length = witness109.length ∧
      ((run (localCut 109)).zipWith check witness109).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf109
end ShanDenseSemantics.FanoMinus.M2434Census
