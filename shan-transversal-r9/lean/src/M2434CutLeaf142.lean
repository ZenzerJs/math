import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness142 : List (List Label × Nat) := [([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],458),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],459),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],460),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],456),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],457),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],461),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],454),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],455),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],451),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],453),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],452),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],511),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],520),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],504),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf142 : Covers (run (localCut 142)) := by
  have hc : (run (localCut 142)).length = witness142.length ∧
      ((run (localCut 142)).zipWith check witness142).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf142
end ShanDenseSemantics.FanoMinus.M2434Census
