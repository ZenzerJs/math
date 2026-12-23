import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness312 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],456),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],457),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],458),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],460),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],459),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],461),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],451),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],453),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],452),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],454),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],455),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],504),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],518),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],511),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf312 : Covers (run (localCut 312)) := by
  have hc : (run (localCut 312)).length = witness312.length ∧
      ((run (localCut 312)).zipWith check witness312).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf312
end ShanDenseSemantics.FanoMinus.M2434Census
