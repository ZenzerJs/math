import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness222 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],469),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],470),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],470),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],466),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],468),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],467),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],463),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],464),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],464),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],462),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],465),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],502),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],504),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],504),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf222 : Covers (run (localCut 222)) := by
  have hc : (run (localCut 222)).length = witness222.length ∧
      ((run (localCut 222)).zipWith check witness222).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf222
end ShanDenseSemantics.FanoMinus.M2434Census
