import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness323 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],83),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],84),([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],85),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],86),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],80),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],81),([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],113),([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf323 : Covers (run (localCut 323)) := by
  have hc : (run (localCut 323)).length = witness323.length ∧
      ((run (localCut 323)).zipWith check witness323).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf323
end ShanDenseSemantics.FanoMinus.M2424Census
