import M2424CutPinned
namespace ShanDenseSemantics.FanoMinus.M2424Census
def witness290 : List (List Label × Nat) := [([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],111),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],110),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],111),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],111),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],111),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],110),([1, 0, 2, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],108),([2, 0, 1, 5, 4, 3, 6, 7, 11, 10, 9, 8, 12, 13],108),([5, 3, 4, 1, 2, 0, 6, 7, 10, 11, 9, 8, 13, 12],108),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],108),([5, 3, 4, 2, 1, 0, 6, 7, 10, 11, 9, 8, 13, 12],109),([1, 0, 2, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],117),([2, 0, 1, 5, 4, 3, 6, 7, 9, 8, 11, 10, 12, 13],117),([5, 3, 4, 1, 2, 0, 6, 7, 8, 9, 11, 10, 13, 12],117),([5, 3, 4, 2, 1, 0, 6, 7, 8, 9, 11, 10, 13, 12],117)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf290 : Covers (run (localCut 290)) := by
  have hc : (run (localCut 290)).length = witness290.length ∧
      ((run (localCut 290)).zipWith check witness290).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf290
end ShanDenseSemantics.FanoMinus.M2424Census
