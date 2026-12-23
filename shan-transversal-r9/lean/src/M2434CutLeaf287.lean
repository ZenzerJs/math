import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness287 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],406),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],407),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],408),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],410),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],409),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],411),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],401),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],402),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],403),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],404),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],405),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],499),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],519),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf287 : Covers (run (localCut 287)) := by
  have hc : (run (localCut 287)).length = witness287.length ∧
      ((run (localCut 287)).zipWith check witness287).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf287
end ShanDenseSemantics.FanoMinus.M2434Census
