import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness237 : List (List Label × Nat) := [([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],75),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],76),([1, 0, 2, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],77),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],79),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],71),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],72),([1, 0, 2, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 0, 2, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],74),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],112),([3, 4, 5, 1, 0, 2, 6, 7, 8, 9, 11, 10, 13, 12],116),([4, 3, 5, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],116),([0, 1, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf237 : Covers (run (localCut 237)) := by
  have hc : (run (localCut 237)).length = witness237.length ∧
      ((run (localCut 237)).zipWith check witness237).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf237
end ShanDenseSemantics.FanoMinus.M2424Census
