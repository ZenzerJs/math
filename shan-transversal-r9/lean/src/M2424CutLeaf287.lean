import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness287 : List (List Label × Nat) := [([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],76),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],75),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],77),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],79),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],72),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],71),([2, 1, 0, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],112),([5, 3, 4, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([5, 3, 4, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([2, 0, 1, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf287 : Covers (run (localCut 287)) := by
  have hc : (run (localCut 287)).length = witness287.length ∧
      ((run (localCut 287)).zipWith check witness287).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf287
end ShanDenseSemantics.FanoMinus.M2424Census
