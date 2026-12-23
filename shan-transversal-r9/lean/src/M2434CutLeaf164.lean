import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness164 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],396),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],397),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],398),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],399),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],399),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],400),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],392),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],393),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],394),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],394),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],395),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],498),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],510),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],510),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf164 : Covers (run (localCut 164)) := by
  have hc : (run (localCut 164)).length = witness164.length ∧
      ((run (localCut 164)).zipWith check witness164).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf164
end ShanDenseSemantics.FanoMinus.M2434Census
