import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness302 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],469),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],470),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],470),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],466),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],468),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],467),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],463),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],464),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],464),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],462),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],465),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],502),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],504),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],504),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf302 : Covers (run (localCut 302)) := by
  have hc : (run (localCut 302)).length = witness302.length ∧
      ((run (localCut 302)).zipWith check witness302).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf302
end ShanDenseSemantics.FanoMinus.M2434Census
