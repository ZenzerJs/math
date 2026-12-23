import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness74 : List (List Label × Nat) := [([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],428),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],430),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],429),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],426),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],427),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],431),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],424),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],421),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],423),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],422),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],425),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],499),([3, 5, 4, 0, 2, 1, 6, 7, 10, 11, 9, 8, 13, 12],501),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],503),([0, 2, 1, 3, 5, 4, 6, 7, 8, 9, 10, 11, 12, 13],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf74 : Covers (run (localCut 74)) := by
  have hc : (run (localCut 74)).length = witness74.length ∧
      ((run (localCut 74)).zipWith check witness74).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf74
end ShanDenseSemantics.FanoMinus.M2434Census
