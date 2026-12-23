import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness77 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],367),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],368),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],369),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],370),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],370),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],371),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],363),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],364),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],365),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],365),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],366),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],505),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],506),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],506),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],507)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf77 : Covers (run (localCut 77)) := by
  have hc : (run (localCut 77)).length = witness77.length ∧
      ((run (localCut 77)).zipWith check witness77).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf77
end ShanDenseSemantics.FanoMinus.M2434Census
