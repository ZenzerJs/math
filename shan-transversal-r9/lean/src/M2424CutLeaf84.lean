import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness84 : List (List Label × Nat) := [([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],75),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],76),([1, 2, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],78),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],77),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],78),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],79),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],72),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],71),([1, 2, 0, 4, 3, 5, 6, 7, 10, 11, 9, 8, 13, 12],73),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],73),([1, 2, 0, 5, 3, 4, 6, 7, 10, 11, 9, 8, 13, 12],74),([2, 1, 0, 5, 3, 4, 6, 7, 10, 11, 8, 9, 12, 13],112),([3, 5, 4, 1, 0, 2, 6, 7, 9, 8, 11, 10, 12, 13],116),([4, 5, 3, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],116),([0, 2, 1, 5, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf84 : Covers (run (localCut 84)) := by
  have hc : (run (localCut 84)).length = witness84.length ∧
      ((run (localCut 84)).zipWith check witness84).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf84
end ShanDenseSemantics.FanoMinus.M2424Census
