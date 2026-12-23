import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness161 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],488),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],489),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],489),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],490),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],491),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],491),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],484),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],485),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],486),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],486),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],487),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],514),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],516),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],518),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf161 : Covers (run (localCut 161)) := by
  have hc : (run (localCut 161)).length = witness161.length ∧
      ((run (localCut 161)).zipWith check witness161).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf161
end ShanDenseSemantics.FanoMinus.M2434Census
