import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness227 : List (List Label × Nat) := [([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],83),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],84),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],86),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],80),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],81),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 4, 3, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf227 : Covers (run (localCut 227)) := by
  have hc : (run (localCut 227)).length = witness227.length ∧
      ((run (localCut 227)).zipWith check witness227).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf227
end ShanDenseSemantics.FanoMinus.M2424Census
