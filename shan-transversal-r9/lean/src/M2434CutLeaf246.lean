import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness246 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],408),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],409),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],410),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],406),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],407),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],411),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],403),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],404),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],401),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],402),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],405),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],510),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],519),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],499),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf246 : Covers (run (localCut 246)) := by
  have hc : (run (localCut 246)).length = witness246.length ∧
      ((run (localCut 246)).zipWith check witness246).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf246
end ShanDenseSemantics.FanoMinus.M2434Census
