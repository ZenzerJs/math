import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness164 : List (List Label × Nat) := [([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],76),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],75),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],77),([2, 0, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],79),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],72),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],71),([2, 0, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],74),([1, 0, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],112),([5, 3, 4, 1, 0, 2, 6, 7, 11, 10, 9, 8, 12, 13],116),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],116),([2, 1, 0, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf164 : Covers (run (localCut 164)) := by
  have hc : (run (localCut 164)).length = witness164.length ∧
      ((run (localCut 164)).zipWith check witness164).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf164
end ShanDenseSemantics.FanoMinus.M2424Census
