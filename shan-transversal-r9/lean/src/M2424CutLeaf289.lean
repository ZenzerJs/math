import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness289 : List (List Label × Nat) := [([4, 3, 5, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],78),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],77),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],78),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],76),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],75),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],79),([4, 3, 5, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],73),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],73),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],72),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],71),([5, 3, 4, 2, 0, 1, 6, 7, 10, 11, 9, 8, 13, 12],74),([4, 3, 5, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13],116),([5, 3, 4, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13],116),([5, 3, 4, 1, 0, 2, 6, 7, 10, 11, 8, 9, 12, 13],112),([5, 3, 4, 2, 1, 0, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf289 : Covers (run (localCut 289)) := by
  have hc : (run (localCut 289)).length = witness289.length ∧
      ((run (localCut 289)).zipWith check witness289).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf289
end ShanDenseSemantics.FanoMinus.M2424Census
