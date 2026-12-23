import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness258 : List (List Label × Nat) := [([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],69),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],69),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],69),([5, 4, 3, 1, 2, 0, 6, 7, 11, 10, 9, 8, 12, 13],68),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],68),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],70),([3, 5, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],66),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],66),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],66),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],65),([5, 4, 3, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],67),([3, 5, 4, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],112),([5, 3, 4, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],112),([5, 4, 3, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],112),([5, 4, 3, 1, 0, 2, 6, 7, 8, 9, 10, 11, 12, 13],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf258 : Covers (run (localCut 258)) := by
  have hc : (run (localCut 258)).length = witness258.length ∧
      ((run (localCut 258)).zipWith check witness258).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf258
end ShanDenseSemantics.FanoMinus.M2424Census
