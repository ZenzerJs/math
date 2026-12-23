import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness307 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],226),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],227),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],227),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],225),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],225),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],228),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],222),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],223),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],223),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],221),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],224),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],505),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],508),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],508),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf307 : Covers (run (localCut 307)) := by
  have hc : (run (localCut 307)).length = witness307.length ∧
      ((run (localCut 307)).zipWith check witness307).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf307
end ShanDenseSemantics.FanoMinus.M2434Census
