import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness79 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],369),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],370),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],370),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],367),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],368),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],371),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],365),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],365),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],363),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],364),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],366),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],506),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],506),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],505),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],507)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf79 : Covers (run (localCut 79)) := by
  have hc : (run (localCut 79)).length = witness79.length ∧
      ((run (localCut 79)).zipWith check witness79).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf79
end ShanDenseSemantics.FanoMinus.M2434Census
