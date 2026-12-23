import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness112 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],466),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],467),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],468),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],469),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],470),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],470),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],462),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],463),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],464),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],464),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],465),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],500),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],502),([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],504),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf112 : Covers (run (localCut 112)) := by
  have hc : (run (localCut 112)).length = witness112.length ∧
      ((run (localCut 112)).zipWith check witness112).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf112
end ShanDenseSemantics.FanoMinus.M2434Census
