import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness304 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],91),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],91),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],93),([0, 2, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],92),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],92),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],94),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],87),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],88),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],88),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],89),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],90),([4, 3, 5, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],114),([4, 5, 3, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],114),([3, 5, 4, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],112),([3, 5, 4, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf304 : Covers (run (localCut 304)) := by
  have hc : (run (localCut 304)).length = witness304.length ∧
      ((run (localCut 304)).zipWith check witness304).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf304
end ShanDenseSemantics.FanoMinus.M2424Census
