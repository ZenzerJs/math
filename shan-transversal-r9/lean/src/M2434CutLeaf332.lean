import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness332 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],458),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],459),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],460),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],456),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],457),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],461),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],454),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],455),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],451),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],452),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],453),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],511),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],520),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],504),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf332 : Covers (run (localCut 332)) := by
  have hc : (run (localCut 332)).length = witness332.length ∧
      ((run (localCut 332)).zipWith check witness332).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf332
end ShanDenseSemantics.FanoMinus.M2434Census
