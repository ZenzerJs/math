import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness121 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],396),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],397),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],398),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],399),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],399),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],400),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],392),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],393),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],394),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],394),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],395),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],498),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],510),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],510),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf121 : Covers (run (localCut 121)) := by
  have hc : (run (localCut 121)).length = witness121.length ∧
      ((run (localCut 121)).zipWith check witness121).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf121
end ShanDenseSemantics.FanoMinus.M2434Census
