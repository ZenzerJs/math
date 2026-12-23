import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness171 : List (List Label × Nat) := [([4, 5, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],78),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],78),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],77),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],75),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],76),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],79),([4, 5, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],73),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],73),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],71),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],72),([5, 4, 3, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],74),([4, 5, 3, 1, 0, 2, 6, 7, 9, 8, 10, 11, 13, 12],116),([5, 4, 3, 1, 0, 2, 6, 7, 9, 8, 10, 11, 13, 12],116),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],112),([5, 4, 3, 1, 0, 2, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf171 : Covers (run (localCut 171)) := by
  have hc : (run (localCut 171)).length = witness171.length ∧
      ((run (localCut 171)).zipWith check witness171).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf171
end ShanDenseSemantics.FanoMinus.M2424Census
