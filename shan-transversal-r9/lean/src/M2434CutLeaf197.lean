import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness197 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],369),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],370),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],370),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],367),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],368),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],371),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],365),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],365),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],364),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],363),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],366),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],506),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],506),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],505),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],507)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf197 : Covers (run (localCut 197)) := by
  have hc : (run (localCut 197)).length = witness197.length ∧
      ((run (localCut 197)).zipWith check witness197).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf197
end ShanDenseSemantics.FanoMinus.M2434Census
