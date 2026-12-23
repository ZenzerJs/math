import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness226 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],436),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],437),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],438),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],439),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],439),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],440),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],432),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],434),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],433),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],435),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],435),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],502),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],516),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],515),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf226 : Covers (run (localCut 226)) := by
  have hc : (run (localCut 226)).length = witness226.length ∧
      ((run (localCut 226)).zipWith check witness226).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf226
end ShanDenseSemantics.FanoMinus.M2434Census
