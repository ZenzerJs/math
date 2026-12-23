import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness324 : List (List Label × Nat) := [([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],83),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],84),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],86),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],81),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],80),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],113),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf324 : Covers (run (localCut 324)) := by
  have hc : (run (localCut 324)).length = witness324.length ∧
      ((run (localCut 324)).zipWith check witness324).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf324
end ShanDenseSemantics.FanoMinus.M2424Census
