import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness347 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],286),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],286),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],287),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],288),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],289),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],290),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],282),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],283),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],283),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],284),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],285),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],504),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],504),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],507),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf347 : Covers (run (localCut 347)) := by
  have hc : (run (localCut 347)).length = witness347.length ∧
      ((run (localCut 347)).zipWith check witness347).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf347
end ShanDenseSemantics.FanoMinus.M2434Census
