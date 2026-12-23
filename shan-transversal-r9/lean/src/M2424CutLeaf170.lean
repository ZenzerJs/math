import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness170 : List (List Label × Nat) := [([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],76),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],75),([2, 0, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],77),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],79),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],72),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],71),([2, 0, 1, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],74),([1, 0, 2, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],112),([5, 4, 3, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],116),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],116),([2, 1, 0, 5, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf170 : Covers (run (localCut 170)) := by
  have hc : (run (localCut 170)).length = witness170.length ∧
      ((run (localCut 170)).zipWith check witness170).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf170
end ShanDenseSemantics.FanoMinus.M2424Census
