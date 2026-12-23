import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness310 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],286),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],286),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],287),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],289),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],288),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],290),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],282),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],283),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],283),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],284),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],285),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],504),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],504),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],507),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf310 : Covers (run (localCut 310)) := by
  have hc : (run (localCut 310)).length = witness310.length ∧
      ((run (localCut 310)).zipWith check witness310).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf310
end ShanDenseSemantics.FanoMinus.M2434Census
