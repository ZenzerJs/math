import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness170 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],406),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],407),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],408),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],409),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],410),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],411),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],401),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],402),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],403),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],404),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],405),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],499),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],510),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],519),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf170 : Covers (run (localCut 170)) := by
  have hc : (run (localCut 170)).length = witness170.length ∧
      ((run (localCut 170)).zipWith check witness170).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf170
end ShanDenseSemantics.FanoMinus.M2434Census
