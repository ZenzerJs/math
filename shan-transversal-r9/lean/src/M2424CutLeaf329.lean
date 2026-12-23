import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness329 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],83),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],84),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([0, 1, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],85),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],86),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],80),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],81),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([0, 1, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],113),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([0, 1, 2, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf329 : Covers (run (localCut 329)) := by
  have hc : (run (localCut 329)).length = witness329.length ∧
      ((run (localCut 329)).zipWith check witness329).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf329
end ShanDenseSemantics.FanoMinus.M2424Census
