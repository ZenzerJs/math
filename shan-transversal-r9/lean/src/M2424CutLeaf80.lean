import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness80 : List (List Label × Nat) := [([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],77),([3, 4, 5, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],78),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],78),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],75),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],76),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],79),([3, 4, 5, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],73),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],73),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],72),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],71),([3, 5, 4, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],74),([4, 3, 5, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],116),([4, 5, 3, 1, 2, 0, 6, 7, 11, 10, 8, 9, 13, 12],116),([3, 5, 4, 2, 1, 0, 6, 7, 11, 10, 8, 9, 13, 12],112),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf80 : Covers (run (localCut 80)) := by
  have hc : (run (localCut 80)).length = witness80.length ∧
      ((run (localCut 80)).zipWith check witness80).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf80
end ShanDenseSemantics.FanoMinus.M2424Census
