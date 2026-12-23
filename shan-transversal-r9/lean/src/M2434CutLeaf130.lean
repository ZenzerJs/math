import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness130 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],495),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],496),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],497),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],495),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],496),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],497),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],492),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],493),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],492),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],493),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],494),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],515),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],520),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],515),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf130 : Covers (run (localCut 130)) := by
  have hc : (run (localCut 130)).length = witness130.length ∧
      ((run (localCut 130)).zipWith check witness130).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf130
end ShanDenseSemantics.FanoMinus.M2434Census
