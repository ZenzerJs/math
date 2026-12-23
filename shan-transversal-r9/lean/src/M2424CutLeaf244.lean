import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness244 : List (List Label × Nat) := [([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],76),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],75),([2, 1, 0, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],77),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],79),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],72),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],71),([2, 1, 0, 4, 3, 5, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 2, 0, 5, 3, 4, 6, 7, 11, 10, 8, 9, 13, 12],112),([5, 3, 4, 1, 0, 2, 6, 7, 8, 9, 11, 10, 13, 12],116),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],116),([2, 0, 1, 5, 3, 4, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf244 : Covers (run (localCut 244)) := by
  have hc : (run (localCut 244)).length = witness244.length ∧
      ((run (localCut 244)).zipWith check witness244).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf244
end ShanDenseSemantics.FanoMinus.M2424Census
