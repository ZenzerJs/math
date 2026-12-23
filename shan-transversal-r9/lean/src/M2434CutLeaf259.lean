import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness259 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],469),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],470),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],470),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],466),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],467),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],468),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],463),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],464),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],464),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],462),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],465),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],502),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],504),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],504),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],500)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf259 : Covers (run (localCut 259)) := by
  have hc : (run (localCut 259)).length = witness259.length ∧
      ((run (localCut 259)).zipWith check witness259).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf259
end ShanDenseSemantics.FanoMinus.M2434Census
