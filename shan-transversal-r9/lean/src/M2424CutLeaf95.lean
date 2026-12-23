import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness95 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],83),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],84),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],86),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],80),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],81),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],82),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],113),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf95 : Covers (run (localCut 95)) := by
  have hc : (run (localCut 95)).length = witness95.length ∧
      ((run (localCut 95)).zipWith check witness95).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf95
end ShanDenseSemantics.FanoMinus.M2424Census
