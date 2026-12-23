import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness264 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],69),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],69),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],69),([5, 4, 3, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],68),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],68),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],70),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],66),([5, 3, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],66),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],66),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],65),([5, 4, 3, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],67),([3, 5, 4, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],112),([5, 3, 4, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],112),([5, 4, 3, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],112),([5, 4, 3, 2, 1, 0, 6, 7, 9, 8, 10, 11, 13, 12],113)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf264 : Covers (run (localCut 264)) := by
  have hc : (run (localCut 264)).length = witness264.length ∧
      ((run (localCut 264)).zipWith check witness264).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf264
end ShanDenseSemantics.FanoMinus.M2424Census
