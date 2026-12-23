import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness313 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],255),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],256),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],256),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],254),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],253),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],257),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],251),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],252),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],252),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],249),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],250),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],507),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],511),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],511),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf313 : Covers (run (localCut 313)) := by
  have hc : (run (localCut 313)).length = witness313.length ∧
      ((run (localCut 313)).zipWith check witness313).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf313
end ShanDenseSemantics.FanoMinus.M2434Census
