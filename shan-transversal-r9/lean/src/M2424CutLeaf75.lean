import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness75 : List (List Label × Nat) := [([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],105),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],106),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],105),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],107),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],107),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],107),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],102),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],103),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],103),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],103),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],104),([1, 2, 0, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],113),([1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],115),([1, 2, 0, 5, 3, 4, 6, 7, 9, 8, 11, 10, 12, 13],115),([1, 2, 0, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf75 : Covers (run (localCut 75)) := by
  have hc : (run (localCut 75)).length = witness75.length ∧
      ((run (localCut 75)).zipWith check witness75).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf75
end ShanDenseSemantics.FanoMinus.M2424Census
