import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness138 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],83),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],84),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],86),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],80),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],81),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],113),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([0, 1, 2, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf138 : Covers (run (localCut 138)) := by
  have hc : (run (localCut 138)).length = witness138.length ∧
      ((run (localCut 138)).zipWith check witness138).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf138
end ShanDenseSemantics.FanoMinus.M2424Census
