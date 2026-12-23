import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness81 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],110),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],111),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],111),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],110),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],111),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],111),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],108),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],108),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],108),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],108),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],109),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],117),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],117),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],117),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf81 : Covers (run (localCut 81)) := by
  have hc : (run (localCut 81)).length = witness81.length ∧
      ((run (localCut 81)).zipWith check witness81).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf81
end ShanDenseSemantics.FanoMinus.M2424Census
