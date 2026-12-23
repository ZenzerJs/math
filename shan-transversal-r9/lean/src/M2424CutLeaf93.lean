import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness93 : List (List Label × Nat) := [([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],110),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],111),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],111),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],111),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],111),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],110),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],108),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],108),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],108),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],108),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],109),([0, 1, 2, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],117),([0, 2, 1, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],117),([3, 5, 4, 1, 2, 0, 6, 7, 9, 8, 11, 10, 12, 13],117),([3, 5, 4, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf93 : Covers (run (localCut 93)) := by
  have hc : (run (localCut 93)).length = witness93.length ∧
      ((run (localCut 93)).zipWith check witness93).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf93
end ShanDenseSemantics.FanoMinus.M2424Census
