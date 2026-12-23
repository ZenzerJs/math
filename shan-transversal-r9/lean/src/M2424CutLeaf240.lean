import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness240 : List (List Label × Nat) := [([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],77),([3, 4, 5, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],78),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],78),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],76),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],75),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],79),([3, 4, 5, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],73),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],73),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],72),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],71),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],74),([4, 3, 5, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],116),([4, 5, 3, 2, 1, 0, 6, 7, 10, 11, 8, 9, 12, 13],116),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 8, 9, 12, 13],112),([3, 5, 4, 2, 0, 1, 6, 7, 8, 9, 10, 11, 12, 13],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf240 : Covers (run (localCut 240)) := by
  have hc : (run (localCut 240)).length = witness240.length ∧
      ((run (localCut 240)).zipWith check witness240).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf240
end ShanDenseSemantics.FanoMinus.M2424Census
