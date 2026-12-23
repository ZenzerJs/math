import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness262 : List (List Label × Nat) := [([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],446),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],447),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],448),([0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 9, 8, 13, 12],449),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],449),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],450),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],441),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],442),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],443),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],444),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],445),([0, 1, 2, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],503),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],517),([3, 4, 5, 0, 2, 1, 6, 7, 11, 10, 9, 8, 12, 13],508),([3, 4, 5, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],518)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf262 : Covers (run (localCut 262)) := by
  have hc : (run (localCut 262)).length = witness262.length ∧
      ((run (localCut 262)).zipWith check witness262).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf262
end ShanDenseSemantics.FanoMinus.M2434Census
