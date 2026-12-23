import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness153 : List (List Label × Nat) := [([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],92),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],93),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],92),([4, 5, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],91),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],91),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],94),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],89),([4, 5, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],88),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],87),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],88),([4, 5, 3, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],90),([1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 11, 10, 13, 12],112),([4, 5, 3, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],114),([4, 5, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],114),([1, 2, 0, 5, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf153 : Covers (run (localCut 153)) := by
  have hc : (run (localCut 153)).length = witness153.length ∧
      ((run (localCut 153)).zipWith check witness153).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf153
end ShanDenseSemantics.FanoMinus.M2424Census
