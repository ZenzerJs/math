import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness78 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],367),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],368),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],369),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],370),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],370),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],371),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],364),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],363),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],365),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],365),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],366),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],505),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],506),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],506),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],507)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf78 : Covers (run (localCut 78)) := by
  have hc : (run (localCut 78)).length = witness78.length ∧
      ((run (localCut 78)).zipWith check witness78).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf78
end ShanDenseSemantics.FanoMinus.M2434Census
