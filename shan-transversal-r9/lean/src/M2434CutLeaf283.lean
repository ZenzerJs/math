import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness283 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],398),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],399),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],399),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],396),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],397),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],400),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],394),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],394),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],392),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],393),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],395),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],510),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],510),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],498),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf283 : Covers (run (localCut 283)) := by
  have hc : (run (localCut 283)).length = witness283.length ∧
      ((run (localCut 283)).zipWith check witness283).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf283
end ShanDenseSemantics.FanoMinus.M2434Census
