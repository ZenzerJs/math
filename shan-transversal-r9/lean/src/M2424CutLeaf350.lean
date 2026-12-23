import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness350 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],85),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],83),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],84),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],86),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],82),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],80),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],81),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 3, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],117),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf350 : Covers (run (localCut 350)) := by
  have hc : (run (localCut 350)).length = witness350.length ∧
      ((run (localCut 350)).zipWith check witness350).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf350
end ShanDenseSemantics.FanoMinus.M2424Census
