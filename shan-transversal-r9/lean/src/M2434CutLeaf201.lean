import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness201 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],396),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],397),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],398),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],399),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],399),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],400),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],392),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],393),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],394),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],394),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],395),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],498),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 11, 10, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],510),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],513)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf201 : Covers (run (localCut 201)) := by
  have hc : (run (localCut 201)).length = witness201.length ∧
      ((run (localCut 201)).zipWith check witness201).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf201
end ShanDenseSemantics.FanoMinus.M2434Census
