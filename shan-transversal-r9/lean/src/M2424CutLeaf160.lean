import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness160 : List (List Label × Nat) := [([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],93),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],92),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],92),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],91),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],91),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],94),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],89),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],88),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],88),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],87),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],90),([2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 11, 10, 13, 12],112),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],114),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],114),([2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf160 : Covers (run (localCut 160)) := by
  have hc : (run (localCut 160)).length = witness160.length ∧
      ((run (localCut 160)).zipWith check witness160).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf160
end ShanDenseSemantics.FanoMinus.M2424Census
