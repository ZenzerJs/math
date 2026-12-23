import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness167 : List (List Label × Nat) := [([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],111),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],111),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],110),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],110),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],111),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],111),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],108),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],108),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],108),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],108),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],109),([1, 2, 0, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],117),([2, 1, 0, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],117),([5, 4, 3, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],117),([5, 4, 3, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf167 : Covers (run (localCut 167)) := by
  have hc : (run (localCut 167)).length = witness167.length ∧
      ((run (localCut 167)).zipWith check witness167).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf167
end ShanDenseSemantics.FanoMinus.M2424Census
