import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness206 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],76),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],75),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],77),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],79),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],71),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],72),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 0, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],112),([3, 5, 4, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],116),([3, 5, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],116),([1, 2, 0, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf206 : Covers (run (localCut 206)) := by
  have hc : (run (localCut 206)).length = witness206.length ∧
      ((run (localCut 206)).zipWith check witness206).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf206
end ShanDenseSemantics.FanoMinus.M2424Census
