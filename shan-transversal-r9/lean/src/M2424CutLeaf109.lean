import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness109 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],92),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],92),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],93),([4, 3, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],91),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],91),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],94),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],89),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],87),([4, 3, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],88),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],88),([4, 3, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],90),([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],112),([4, 3, 5, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],114),([4, 3, 5, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],114),([1, 0, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf109 : Covers (run (localCut 109)) := by
  have hc : (run (localCut 109)).length = witness109.length ∧
      ((run (localCut 109)).zipWith check witness109).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf109
end ShanDenseSemantics.FanoMinus.M2424Census
