import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness181 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],254),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],253),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],255),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],256),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],256),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],257),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],249),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],250),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],251),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],252),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],252),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],500),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],507),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 8, 9, 12, 13],511),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 8, 9, 12, 13],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf181 : Covers (run (localCut 181)) := by
  have hc : (run (localCut 181)).length = witness181.length ∧
      ((run (localCut 181)).zipWith check witness181).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf181
end ShanDenseSemantics.FanoMinus.M2434Census
