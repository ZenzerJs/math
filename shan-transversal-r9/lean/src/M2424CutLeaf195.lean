import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness195 : List (List Label × Nat) := [([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],75),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],76),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],77),([1, 2, 0, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],78),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],79),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],72),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],71),([1, 2, 0, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],73),([1, 2, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],74),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],112),([4, 5, 3, 1, 0, 2, 6, 7, 10, 11, 9, 8, 13, 12],116),([4, 5, 3, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],116),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf195 : Covers (run (localCut 195)) := by
  have hc : (run (localCut 195)).length = witness195.length ∧
      ((run (localCut 195)).zipWith check witness195).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf195
end ShanDenseSemantics.FanoMinus.M2424Census
