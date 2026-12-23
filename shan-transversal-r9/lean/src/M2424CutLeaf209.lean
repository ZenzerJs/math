import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness209 : List (List Label × Nat) := [([4, 5, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],78),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],78),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],77),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],75),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],76),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],79),([4, 5, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],73),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],73),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],72),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],71),([5, 4, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],74),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],116),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],116),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],112),([5, 4, 3, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf209 : Covers (run (localCut 209)) := by
  have hc : (run (localCut 209)).length = witness209.length ∧
      ((run (localCut 209)).zipWith check witness209).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf209
end ShanDenseSemantics.FanoMinus.M2424Census
