import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness181 : List (List Label × Nat) := [([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],84),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],83),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],85),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],86),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],80),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],81),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],113),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([0, 2, 1, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf181 : Covers (run (localCut 181)) := by
  have hc : (run (localCut 181)).length = witness181.length ∧
      ((run (localCut 181)).zipWith check witness181).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf181
end ShanDenseSemantics.FanoMinus.M2424Census
