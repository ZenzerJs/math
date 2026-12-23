import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness305 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],446),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],447),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],448),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],449),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],449),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],450),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],441),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],442),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],443),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],444),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],445),([0, 1, 2, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],503),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],517),([3, 4, 5, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],508),([3, 4, 5, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf305 : Covers (run (localCut 305)) := by
  have hc : (run (localCut 305)).length = witness305.length ∧
      ((run (localCut 305)).zipWith check witness305).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf305
end ShanDenseSemantics.FanoMinus.M2434Census
