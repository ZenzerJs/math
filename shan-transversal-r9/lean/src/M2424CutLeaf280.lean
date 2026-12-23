import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness280 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],75),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],76),([1, 0, 2, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],77),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],79),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],71),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],72),([1, 0, 2, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],74),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],112),([3, 4, 5, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([3, 4, 5, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([0, 1, 2, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf280 : Covers (run (localCut 280)) := by
  have hc : (run (localCut 280)).length = witness280.length ∧
      ((run (localCut 280)).zipWith check witness280).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf280
end ShanDenseSemantics.FanoMinus.M2424Census
