import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness69 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],466),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],467),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],468),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],469),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],470),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],470),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],462),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],463),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],464),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],464),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],465),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],500),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],502),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],504),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf69 : Covers (run (localCut 69)) := by
  have hc : (run (localCut 69)).length = witness69.length ∧
      ((run (localCut 69)).zipWith check witness69).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf69
end ShanDenseSemantics.FanoMinus.M2434Census
