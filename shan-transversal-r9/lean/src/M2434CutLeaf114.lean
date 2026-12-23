import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness114 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],225),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],225),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],226),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],227),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],227),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],228),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],221),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],222),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],223),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],223),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],224),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],505),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],508),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],508),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf114 : Covers (run (localCut 114)) := by
  have hc : (run (localCut 114)).length = witness114.length ∧
      ((run (localCut 114)).zipWith check witness114).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf114
end ShanDenseSemantics.FanoMinus.M2434Census
