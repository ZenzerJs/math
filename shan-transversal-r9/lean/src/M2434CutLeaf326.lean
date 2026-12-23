import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness326 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],438),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],439),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],439),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],436),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],437),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],440),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],435),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],435),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],432),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],433),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],434),([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],515),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],515),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],502),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],516)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf326 : Covers (run (localCut 326)) := by
  have hc : (run (localCut 326)).length = witness326.length ∧
      ((run (localCut 326)).zipWith check witness326).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf326
end ShanDenseSemantics.FanoMinus.M2434Census
