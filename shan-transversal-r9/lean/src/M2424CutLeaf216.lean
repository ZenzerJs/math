import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness216 : List (List Label × Nat) := [([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],107),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],107),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],107),([5, 4, 3, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],105),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],105),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],106),([3, 5, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],103),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],103),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],103),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],102),([5, 4, 3, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],104),([3, 5, 4, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],115),([5, 3, 4, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],115),([5, 4, 3, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],115),([5, 4, 3, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf216 : Covers (run (localCut 216)) := by
  have hc : (run (localCut 216)).length = witness216.length ∧
      ((run (localCut 216)).zipWith check witness216).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf216
end ShanDenseSemantics.FanoMinus.M2424Census
