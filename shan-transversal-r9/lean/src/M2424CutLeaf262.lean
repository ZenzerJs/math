import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness262 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],91),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],91),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],93),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],92),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],92),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],94),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],88),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],87),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],88),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],89),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],90),([4, 3, 5, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],114),([5, 4, 3, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],114),([5, 3, 4, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],112),([5, 3, 4, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf262 : Covers (run (localCut 262)) := by
  have hc : (run (localCut 262)).length = witness262.length ∧
      ((run (localCut 262)).zipWith check witness262).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf262
end ShanDenseSemantics.FanoMinus.M2424Census
