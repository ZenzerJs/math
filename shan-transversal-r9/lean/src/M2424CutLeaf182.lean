import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness182 : List (List Label × Nat) := [([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],84),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],83),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],85),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],86),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],81),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],80),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],113),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf182 : Covers (run (localCut 182)) := by
  have hc : (run (localCut 182)).length = witness182.length ∧
      ((run (localCut 182)).zipWith check witness182).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf182
end ShanDenseSemantics.FanoMinus.M2424Census
