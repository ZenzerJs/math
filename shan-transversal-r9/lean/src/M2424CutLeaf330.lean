import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness330 : List (List Label × Nat) := [([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],84),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],83),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],86),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],81),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],80),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],113),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf330 : Covers (run (localCut 330)) := by
  have hc : (run (localCut 330)).length = witness330.length ∧
      ((run (localCut 330)).zipWith check witness330).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf330
end ShanDenseSemantics.FanoMinus.M2424Census
