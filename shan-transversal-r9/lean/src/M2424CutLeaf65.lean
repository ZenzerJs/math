import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness65 : List (List Label × Nat) := [([1, 2, 0, 5, 4, 3, 6, 7, 10, 11, 9, 8, 13, 12],68),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],68),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],69),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],69),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],69),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],70),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],65),([2, 1, 0, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],66),([2, 1, 0, 5, 3, 4, 6, 7, 11, 10, 9, 8, 12, 13],66),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],66),([2, 1, 0, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],67),([1, 0, 2, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],112),([1, 0, 2, 5, 3, 4, 6, 7, 9, 8, 10, 11, 13, 12],112),([1, 0, 2, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],112),([1, 0, 2, 5, 4, 3, 6, 7, 9, 8, 10, 11, 13, 12],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf65 : Covers (run (localCut 65)) := by
  have hc : (run (localCut 65)).length = witness65.length ∧
      ((run (localCut 65)).zipWith check witness65).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf65
end ShanDenseSemantics.FanoMinus.M2424Census
