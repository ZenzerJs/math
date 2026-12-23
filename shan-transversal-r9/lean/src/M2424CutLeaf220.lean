import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness220 : List (List Label × Nat) := [([1, 2, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],91),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],91),([2, 1, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],92),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],93),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],92),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],94),([1, 2, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],88),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],88),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],87),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],89),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],90),([4, 5, 3, 1, 2, 0, 6, 7, 9, 8, 10, 11, 13, 12],114),([5, 4, 3, 1, 2, 0, 6, 7, 9, 8, 10, 11, 13, 12],114),([5, 4, 3, 1, 2, 0, 6, 7, 9, 8, 11, 10, 12, 13],112),([5, 4, 3, 1, 2, 0, 6, 7, 9, 8, 10, 11, 13, 12],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf220 : Covers (run (localCut 220)) := by
  have hc : (run (localCut 220)).length = witness220.length ∧
      ((run (localCut 220)).zipWith check witness220).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf220
end ShanDenseSemantics.FanoMinus.M2424Census
