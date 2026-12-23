import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness348 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],456),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],457),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],458),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],459),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],460),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],461),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],451),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],452),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],453),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],454),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],455),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],504),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],518),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],511),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf348 : Covers (run (localCut 348)) := by
  have hc : (run (localCut 348)).length = witness348.length ∧
      ((run (localCut 348)).zipWith check witness348).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf348
end ShanDenseSemantics.FanoMinus.M2434Census
