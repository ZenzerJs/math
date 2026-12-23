import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness286 : List (List Label × Nat) := [([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],75),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],76),([0, 1, 2, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],78),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],77),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],79),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],71),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],72),([0, 1, 2, 4, 5, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],73),([0, 1, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],74),([1, 2, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],112),([4, 3, 5, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([4, 3, 5, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],116),([1, 0, 2, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf286 : Covers (run (localCut 286)) := by
  have hc : (run (localCut 286)).length = witness286.length ∧
      ((run (localCut 286)).zipWith check witness286).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf286
end ShanDenseSemantics.FanoMinus.M2424Census
