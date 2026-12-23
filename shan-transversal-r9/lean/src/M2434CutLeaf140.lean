import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness140 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],287),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],288),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],289),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],286),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],286),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],290),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],284),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],285),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],282),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],283),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],283),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],507),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],513),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],504),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf140 : Covers (run (localCut 140)) := by
  have hc : (run (localCut 140)).length = witness140.length ∧
      ((run (localCut 140)).zipWith check witness140).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf140
end ShanDenseSemantics.FanoMinus.M2434Census
