import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness129 : List (List Label × Nat) := [([4, 3, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],78),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],77),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],78),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],76),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],75),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],79),([4, 3, 5, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],73),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],73),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],72),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],71),([5, 3, 4, 2, 1, 0, 6, 7, 11, 10, 9, 8, 12, 13],74),([3, 4, 5, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],116),([5, 4, 3, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],116),([5, 3, 4, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],112),([5, 3, 4, 2, 0, 1, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf129 : Covers (run (localCut 129)) := by
  have hc : (run (localCut 129)).length = witness129.length ∧
      ((run (localCut 129)).zipWith check witness129).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf129
end ShanDenseSemantics.FanoMinus.M2424Census
