import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness261 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],278),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],278),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],279),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],280),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],280),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],281),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],274),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],275),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],275),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],276),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],277),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],503),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],503),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],505),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],516)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf261 : Covers (run (localCut 261)) := by
  have hc : (run (localCut 261)).length = witness261.length ∧
      ((run (localCut 261)).zipWith check witness261).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf261
end ShanDenseSemantics.FanoMinus.M2434Census
