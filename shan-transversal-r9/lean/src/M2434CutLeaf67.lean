import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness67 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],428),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],429),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],430),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],426),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],427),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],431),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],424),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],421),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],422),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],423),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],425),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 10, 13, 12],499),([3, 4, 5, 0, 1, 2, 6, 7, 10, 11, 9, 8, 13, 12],501),([0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 11, 10, 13, 12],503),([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf67 : Covers (run (localCut 67)) := by
  have hc : (run (localCut 67)).length = witness67.length ∧
      ((run (localCut 67)).zipWith check witness67).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf67
end ShanDenseSemantics.FanoMinus.M2434Census
