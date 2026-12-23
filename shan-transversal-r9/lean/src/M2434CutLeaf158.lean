import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness158 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],279),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],280),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],280),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],278),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],278),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],281),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],276),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],274),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],275),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],275),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],277),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],505),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 8, 9, 12, 13],503),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],503),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 8, 9, 12, 13],516)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf158 : Covers (run (localCut 158)) := by
  have hc : (run (localCut 158)).length = witness158.length ∧
      ((run (localCut 158)).zipWith check witness158).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf158
end ShanDenseSemantics.FanoMinus.M2434Census
