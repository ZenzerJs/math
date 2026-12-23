import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness195 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],367),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],368),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],369),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],370),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],370),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],371),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],364),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],363),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],365),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],365),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],366),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],505),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],506),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],506),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],507)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf195 : Covers (run (localCut 195)) := by
  have hc : (run (localCut 195)).length = witness195.length ∧
      ((run (localCut 195)).zipWith check witness195).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf195
end ShanDenseSemantics.FanoMinus.M2434Census
