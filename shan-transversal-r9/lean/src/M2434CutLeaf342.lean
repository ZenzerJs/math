import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness342 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],436),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],437),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],438),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],439),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],439),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],440),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],432),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],433),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],434),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],435),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],435),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],502),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],516),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],515),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf342 : Covers (run (localCut 342)) := by
  have hc : (run (localCut 342)).length = witness342.length ∧
      ((run (localCut 342)).zipWith check witness342).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf342
end ShanDenseSemantics.FanoMinus.M2434Census
