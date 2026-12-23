import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness118 : List (List Label × Nat) := [([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],106),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],105),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],105),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],107),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],107),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],107),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],102),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],103),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],103),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],103),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],104),([2, 1, 0, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],113),([2, 1, 0, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],115),([2, 1, 0, 5, 3, 4, 6, 7, 9, 8, 11, 10, 12, 13],115),([2, 1, 0, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],115)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf118 : Covers (run (localCut 118)) := by
  have hc : (run (localCut 118)).length = witness118.length ∧
      ((run (localCut 118)).zipWith check witness118).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf118
end ShanDenseSemantics.FanoMinus.M2424Census
