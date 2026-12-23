import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness356 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],255),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],256),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],256),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],254),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],253),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],257),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],251),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],252),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],252),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],249),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],250),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],507),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],511),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 8, 9, 13, 12],511),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 8, 9, 13, 12],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf356 : Covers (run (localCut 356)) := by
  have hc : (run (localCut 356)).length = witness356.length ∧
      ((run (localCut 356)).zipWith check witness356).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf356
end ShanDenseSemantics.FanoMinus.M2434Census
