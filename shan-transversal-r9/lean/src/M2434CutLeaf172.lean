import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness172 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],408),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],410),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],409),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],406),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],407),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],411),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],403),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],404),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],401),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],402),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],405),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],519),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],499),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf172 : Covers (run (localCut 172)) := by
  have hc : (run (localCut 172)).length = witness172.length ∧
      ((run (localCut 172)).zipWith check witness172).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf172
end ShanDenseSemantics.FanoMinus.M2434Census
