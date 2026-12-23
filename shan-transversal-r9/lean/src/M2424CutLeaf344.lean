import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness344 : List (List Label × Nat) := [([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],83),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],84),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],86),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],80),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],81),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf344 : Covers (run (localCut 344)) := by
  have hc : (run (localCut 344)).length = witness344.length ∧
      ((run (localCut 344)).zipWith check witness344).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf344
end ShanDenseSemantics.FanoMinus.M2424Census
