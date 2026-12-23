import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness176 : List (List Label × Nat) := [([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],76),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],75),([2, 0, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],77),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],79),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],72),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],71),([2, 0, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([2, 0, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],74),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 8, 9, 12, 13],112),([5, 4, 3, 1, 2, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([5, 4, 3, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([2, 1, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf176 : Covers (run (localCut 176)) := by
  have hc : (run (localCut 176)).length = witness176.length ∧
      ((run (localCut 176)).zipWith check witness176).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf176
end ShanDenseSemantics.FanoMinus.M2424Census
