import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness204 : List (List Label × Nat) := [([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],111),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],110),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],111),([5, 3, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],110),([5, 3, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],111),([5, 3, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],111),([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],108),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],108),([5, 3, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],108),([5, 3, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],108),([5, 3, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],109),([1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],117),([2, 0, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],117),([5, 3, 4, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],117),([5, 3, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf204 : Covers (run (localCut 204)) := by
  have hc : (run (localCut 204)).length = witness204.length ∧
      ((run (localCut 204)).zipWith check witness204).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf204
end ShanDenseSemantics.FanoMinus.M2424Census
