import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness263 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],446),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],447),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],448),([0, 2, 1, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],449),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],449),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],450),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],441),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],443),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],442),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],444),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],445),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],503),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],517),([3, 5, 4, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],508),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf263 : Covers (run (localCut 263)) := by
  have hc : (run (localCut 263)).length = witness263.length ∧
      ((run (localCut 263)).zipWith check witness263).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf263
end ShanDenseSemantics.FanoMinus.M2434Census
