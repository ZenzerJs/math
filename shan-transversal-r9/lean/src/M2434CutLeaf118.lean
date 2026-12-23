import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness118 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],488),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],489),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],489),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],490),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],491),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],491),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],484),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],485),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],486),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],486),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],487),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],514),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],516),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],518),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf118 : Covers (run (localCut 118)) := by
  have hc : (run (localCut 118)).length = witness118.length ∧
      ((run (localCut 118)).zipWith check witness118).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf118
end ShanDenseSemantics.FanoMinus.M2434Census
