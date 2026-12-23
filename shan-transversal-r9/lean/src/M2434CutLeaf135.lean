import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness135 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],408),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],409),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],410),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],406),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],407),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],411),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],403),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],404),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],401),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],402),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],405),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],519),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],499),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf135 : Covers (run (localCut 135)) := by
  have hc : (run (localCut 135)).length = witness135.length ∧
      ((run (localCut 135)).zipWith check witness135).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf135
end ShanDenseSemantics.FanoMinus.M2434Census
