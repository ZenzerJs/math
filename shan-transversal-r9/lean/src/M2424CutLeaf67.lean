import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness67 : List (List Label × Nat) := [([3, 4, 5, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],92),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],92),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],93),([4, 3, 5, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],91),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],91),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],94),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],89),([4, 3, 5, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],88),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],87),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],88),([4, 3, 5, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],90),([1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 11, 10, 12, 13],112),([4, 3, 5, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],114),([4, 3, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],114),([1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf67 : Covers (run (localCut 67)) := by
  have hc : (run (localCut 67)).length = witness67.length ∧
      ((run (localCut 67)).zipWith check witness67).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf67
end ShanDenseSemantics.FanoMinus.M2424Census
