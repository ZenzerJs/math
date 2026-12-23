import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness117 : List (List Label × Nat) := [([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],93),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],92),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],92),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],91),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],91),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],94),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],89),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],88),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],88),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],87),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],90),([2, 1, 0, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],112),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],114),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],114),([2, 1, 0, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf117 : Covers (run (localCut 117)) := by
  have hc : (run (localCut 117)).length = witness117.length ∧
      ((run (localCut 117)).zipWith check witness117).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf117
end ShanDenseSemantics.FanoMinus.M2424Census
