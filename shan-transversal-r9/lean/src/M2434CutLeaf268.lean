import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness268 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],456),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],457),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],458),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],459),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],460),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],461),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],451),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],452),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],453),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],454),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],455),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],504),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],518),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],511),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],520)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf268 : Covers (run (localCut 268)) := by
  have hc : (run (localCut 268)).length = witness268.length ∧
      ((run (localCut 268)).zipWith check witness268).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf268
end ShanDenseSemantics.FanoMinus.M2434Census
