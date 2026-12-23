import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness344 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],389),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],390),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],390),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],387),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],388),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],391),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],385),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],386),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],386),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],383),([3, 5, 4, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],384),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],512),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],515),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],515),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf344 : Covers (run (localCut 344)) := by
  have hc : (run (localCut 344)).length = witness344.length ∧
      ((run (localCut 344)).zipWith check witness344).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf344
end ShanDenseSemantics.FanoMinus.M2434Census
