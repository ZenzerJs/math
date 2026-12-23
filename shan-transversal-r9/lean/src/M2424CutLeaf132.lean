import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness132 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],75),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],76),([0, 1, 2, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],77),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],79),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],71),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],72),([0, 1, 2, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([0, 1, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],74),([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],112),([4, 3, 5, 1, 2, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([4, 3, 5, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([1, 0, 2, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf132 : Covers (run (localCut 132)) := by
  have hc : (run (localCut 132)).length = witness132.length ∧
      ((run (localCut 132)).zipWith check witness132).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf132
end ShanDenseSemantics.FanoMinus.M2424Census
