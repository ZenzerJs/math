import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness357 : List (List Label × Nat) := [([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 3, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],84),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],83),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],86),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 3, 4, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],81),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 9, 8, 12, 13],80),([3, 5, 4, 2, 0, 1, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 3, 4, 2, 0, 1, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 2, 0, 1, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 8, 9, 13, 12],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf357 : Covers (run (localCut 357)) := by
  have hc : (run (localCut 357)).length = witness357.length ∧
      ((run (localCut 357)).zipWith check witness357).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf357
end ShanDenseSemantics.FanoMinus.M2424Census
