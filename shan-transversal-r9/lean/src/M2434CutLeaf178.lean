import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness178 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],408),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],410),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],409),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],406),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],407),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],411),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],403),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],404),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],401),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],402),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],405),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],510),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],519),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],499),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf178 : Covers (run (localCut 178)) := by
  have hc : (run (localCut 178)).length = witness178.length ∧
      ((run (localCut 178)).zipWith check witness178).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf178
end ShanDenseSemantics.FanoMinus.M2434Census
