import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness212 : List (List Label × Nat) := [([0, 1, 2, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],91),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],91),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],92),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],92),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],93),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],94),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],87),([0, 1, 2, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],88),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],88),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],89),([0, 2, 1, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],90),([4, 3, 5, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],114),([4, 5, 3, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],114),([3, 5, 4, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],112),([3, 5, 4, 1, 0, 2, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf212 : Covers (run (localCut 212)) := by
  have hc : (run (localCut 212)).length = witness212.length ∧
      ((run (localCut 212)).zipWith check witness212).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf212
end ShanDenseSemantics.FanoMinus.M2424Census
