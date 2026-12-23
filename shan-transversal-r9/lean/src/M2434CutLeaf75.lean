import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness75 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],466),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],468),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],467),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],469),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],470),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],470),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],462),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],463),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],464),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],464),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],465),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],500),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],502),([0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],504),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf75 : Covers (run (localCut 75)) := by
  have hc : (run (localCut 75)).length = witness75.length ∧
      ((run (localCut 75)).zipWith check witness75).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf75
end ShanDenseSemantics.FanoMinus.M2434Census
