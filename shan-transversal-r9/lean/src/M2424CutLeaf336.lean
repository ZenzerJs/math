import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness336 : List (List Label × Nat) := [([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],84),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],83),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],85),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],86),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],81),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],80),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],82),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],82),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],113),([2, 0, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([2, 0, 1, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],117),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf336 : Covers (run (localCut 336)) := by
  have hc : (run (localCut 336)).length = witness336.length ∧
      ((run (localCut 336)).zipWith check witness336).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf336
end ShanDenseSemantics.FanoMinus.M2424Census
