import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness95 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],387),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],388),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],389),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],390),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],390),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],391),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],383),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],384),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],385),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],386),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],386),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],514),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],512),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],515),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],515)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf95 : Covers (run (localCut 95)) := by
  have hc : (run (localCut 95)).length = witness95.length ∧
      ((run (localCut 95)).zipWith check witness95).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf95
end ShanDenseSemantics.FanoMinus.M2434Census
