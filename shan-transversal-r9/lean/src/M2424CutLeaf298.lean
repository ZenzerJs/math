import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness298 : List (List Label × Nat) := [([0, 1, 2, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],91),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],91),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],92),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],93),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],92),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],94),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],87),([0, 1, 2, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],88),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],88),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],89),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],90),([4, 3, 5, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],114),([4, 5, 3, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],114),([3, 5, 4, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],112),([3, 5, 4, 1, 2, 0, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf298 : Covers (run (localCut 298)) := by
  have hc : (run (localCut 298)).length = witness298.length ∧
      ((run (localCut 298)).zipWith check witness298).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf298
end ShanDenseSemantics.FanoMinus.M2424Census
