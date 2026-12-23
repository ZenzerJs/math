import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness327 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],438),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],439),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],439),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],436),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],437),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],440),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],435),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],435),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],432),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],434),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],433),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],515),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],515),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],502),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],516)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf327 : Covers (run (localCut 327)) := by
  have hc : (run (localCut 327)).length = witness327.length ∧
      ((run (localCut 327)).zipWith check witness327).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf327
end ShanDenseSemantics.FanoMinus.M2434Census
