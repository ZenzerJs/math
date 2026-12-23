import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness345 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],389),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],390),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],390),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],387),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],388),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],391),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],385),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],386),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],386),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],384),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],383),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],512),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],515),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],515),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],514)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf345 : Covers (run (localCut 345)) := by
  have hc : (run (localCut 345)).length = witness345.length ∧
      ((run (localCut 345)).zipWith check witness345).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf345
end ShanDenseSemantics.FanoMinus.M2434Census
