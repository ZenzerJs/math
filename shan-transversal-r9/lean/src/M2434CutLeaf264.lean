import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness264 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],226),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],227),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],227),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],225),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],225),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],228),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],222),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],223),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],223),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],221),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],224),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],505),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],508),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],508),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf264 : Covers (run (localCut 264)) := by
  have hc : (run (localCut 264)).length = witness264.length ∧
      ((run (localCut 264)).zipWith check witness264).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf264
end ShanDenseSemantics.FanoMinus.M2434Census
