import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness228 : List (List Label × Nat) := [([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],85),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],83),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],84),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],86),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],82),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],81),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],80),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],117),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf228 : Covers (run (localCut 228)) := by
  have hc : (run (localCut 228)).length = witness228.length ∧
      ((run (localCut 228)).zipWith check witness228).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf228
end ShanDenseSemantics.FanoMinus.M2424Census
