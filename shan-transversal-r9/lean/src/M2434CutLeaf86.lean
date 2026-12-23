import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness86 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],398),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],399),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],399),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],396),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],397),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],400),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],394),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],394),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],392),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],393),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],395),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],510),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],510),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],498),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf86 : Covers (run (localCut 86)) := by
  have hc : (run (localCut 86)).length = witness86.length ∧
      ((run (localCut 86)).zipWith check witness86).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf86
end ShanDenseSemantics.FanoMinus.M2434Census
