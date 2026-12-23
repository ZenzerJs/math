import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness96 : List (List Label × Nat) := [([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],83),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],84),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],85),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],86),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],81),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],80),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],82),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],82),([2, 1, 0, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],113),([1, 2, 0, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],117),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf96 : Covers (run (localCut 96)) := by
  have hc : (run (localCut 96)).length = witness96.length ∧
      ((run (localCut 96)).zipWith check witness96).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf96
end ShanDenseSemantics.FanoMinus.M2424Census
