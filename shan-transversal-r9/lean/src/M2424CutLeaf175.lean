import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness175 : List (List Label × Nat) := [([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],76),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],75),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],78),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],77),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],79),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],71),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],72),([0, 2, 1, 4, 5, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],73),([0, 2, 1, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],74),([1, 0, 2, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],112),([4, 5, 3, 1, 2, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([4, 5, 3, 2, 1, 0, 6, 7, 9, 8, 11, 10, 12, 13],116),([1, 2, 0, 5, 4, 3, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf175 : Covers (run (localCut 175)) := by
  have hc : (run (localCut 175)).length = witness175.length ∧
      ((run (localCut 175)).zipWith check witness175).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf175
end ShanDenseSemantics.FanoMinus.M2424Census
