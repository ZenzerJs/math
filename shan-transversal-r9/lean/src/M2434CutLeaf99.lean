import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness99 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],438),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],439),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],439),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],436),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],437),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],440),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],435),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],435),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],432),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],434),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],433),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],515),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],515),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],502),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],516)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf99 : Covers (run (localCut 99)) := by
  have hc : (run (localCut 99)).length = witness99.length ∧
      ((run (localCut 99)).zipWith check witness99).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf99
end ShanDenseSemantics.FanoMinus.M2434Census
