import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness292 : List (List Label × Nat) := [([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],76),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],75),([0, 2, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],77),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],79),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],71),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],72),([0, 2, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 2, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],112),([4, 5, 3, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([4, 5, 3, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([1, 2, 0, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf292 : Covers (run (localCut 292)) := by
  have hc : (run (localCut 292)).length = witness292.length ∧
      ((run (localCut 292)).zipWith check witness292).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf292
end ShanDenseSemantics.FanoMinus.M2424Census
