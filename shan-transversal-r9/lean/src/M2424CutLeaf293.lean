import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness293 : List (List Label × Nat) := [([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],76),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],75),([2, 0, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],77),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],79),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],72),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],71),([2, 0, 1, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 8, 9, 13, 12],112),([5, 4, 3, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([5, 4, 3, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([2, 1, 0, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf293 : Covers (run (localCut 293)) := by
  have hc : (run (localCut 293)).length = witness293.length ∧
      ((run (localCut 293)).zipWith check witness293).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf293
end ShanDenseSemantics.FanoMinus.M2424Census
