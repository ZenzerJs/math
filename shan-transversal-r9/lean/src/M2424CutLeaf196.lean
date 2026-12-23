import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness196 : List (List Label × Nat) := [([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],77),([3, 4, 5, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],78),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],78),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],75),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],76),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],79),([3, 4, 5, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],73),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],73),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],71),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],72),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],74),([4, 3, 5, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],116),([4, 5, 3, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],116),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],112),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf196 : Covers (run (localCut 196)) := by
  have hc : (run (localCut 196)).length = witness196.length ∧
      ((run (localCut 196)).zipWith check witness196).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf196
end ShanDenseSemantics.FanoMinus.M2424Census
