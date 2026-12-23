import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness331 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],287),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],288),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],289),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],286),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],286),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],290),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],284),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],285),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],282),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],283),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],283),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],507),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],513),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],504),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf331 : Covers (run (localCut 331)) := by
  have hc : (run (localCut 331)).length = witness331.length ∧
      ((run (localCut 331)).zipWith check witness331).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf331
end ShanDenseSemantics.FanoMinus.M2434Census
