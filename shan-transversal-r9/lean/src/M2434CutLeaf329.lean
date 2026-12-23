import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness329 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],253),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],254),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],255),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],256),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],256),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],257),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],249),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],250),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],251),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],252),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],252),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],500),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],507),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 8, 9, 13, 12],511),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 8, 9, 13, 12],511)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf329 : Covers (run (localCut 329)) := by
  have hc : (run (localCut 329)).length = witness329.length ∧
      ((run (localCut 329)).zipWith check witness329).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf329
end ShanDenseSemantics.FanoMinus.M2434Census
