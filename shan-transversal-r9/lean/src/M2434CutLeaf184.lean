import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness184 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],458),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],460),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],459),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],456),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],457),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],461),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],454),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],455),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],451),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],452),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],453),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],511),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],520),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],504),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf184 : Covers (run (localCut 184)) := by
  have hc : (run (localCut 184)).length = witness184.length ∧
      ((run (localCut 184)).zipWith check witness184).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf184
end ShanDenseSemantics.FanoMinus.M2434Census
