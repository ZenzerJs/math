import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness227 : List (List Label × Nat) := [([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],389),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],390),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],390),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],387),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],388),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],391),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],385),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],386),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],386),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],383),([3, 5, 4, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],384),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],512),([3, 4, 5, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],515),([3, 5, 4, 0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13],515),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf227 : Covers (run (localCut 227)) := by
  have hc : (run (localCut 227)).length = witness227.length ∧
      ((run (localCut 227)).zipWith check witness227).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf227
end ShanDenseSemantics.FanoMinus.M2434Census
