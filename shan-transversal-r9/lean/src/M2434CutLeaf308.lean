import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness308 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],490),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],491),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],491),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],488),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],489),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],489),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],485),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],486),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],486),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],484),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],487),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],516),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],518),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],518),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf308 : Covers (run (localCut 308)) := by
  have hc : (run (localCut 308)).length = witness308.length ∧
      ((run (localCut 308)).zipWith check witness308).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf308
end ShanDenseSemantics.FanoMinus.M2434Census
