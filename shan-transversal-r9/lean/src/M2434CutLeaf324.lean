import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness324 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],387),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],388),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],389),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],390),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],390),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],391),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],384),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],383),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],385),([0, 2, 1, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],386),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],386),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],514),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],512),([0, 2, 1, 3, 4, 5, 6, 7, 9, 8, 10, 11, 13, 12],515),([0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 10, 11, 13, 12],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf324 : Covers (run (localCut 324)) := by
  have hc : (run (localCut 324)).length = witness324.length ∧
      ((run (localCut 324)).zipWith check witness324).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf324
end ShanDenseSemantics.FanoMinus.M2434Census
