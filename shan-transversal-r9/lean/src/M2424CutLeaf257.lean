import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness257 : List (List Label × Nat) := [([1, 2, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],91),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],91),([2, 1, 0, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],92),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],92),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],93),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],94),([1, 2, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],88),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],88),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],87),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],89),([2, 1, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],90),([4, 5, 3, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],114),([5, 4, 3, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],114),([5, 4, 3, 1, 0, 2, 6, 7, 8, 9, 11, 10, 13, 12],112),([5, 4, 3, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf257 : Covers (run (localCut 257)) := by
  have hc : (run (localCut 257)).length = witness257.length ∧
      ((run (localCut 257)).zipWith check witness257).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf257
end ShanDenseSemantics.FanoMinus.M2424Census
