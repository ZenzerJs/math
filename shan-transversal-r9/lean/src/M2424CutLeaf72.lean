import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness72 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],92),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],93),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],92),([4, 5, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],91),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],91),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],94),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],89),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],87),([4, 5, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],88),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],88),([4, 5, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],90),([1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],112),([4, 5, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],114),([4, 5, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],114),([1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf72 : Covers (run (localCut 72)) := by
  have hc : (run (localCut 72)).length = witness72.length ∧
      ((run (localCut 72)).zipWith check witness72).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf72
end ShanDenseSemantics.FanoMinus.M2424Census
