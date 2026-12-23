import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness220 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],426),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],427),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],428),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],430),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],429),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],431),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],421),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],423),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],422),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],424),([0, 2, 1, 3, 5, 4, 6, 7, 10, 11, 9, 8, 13, 12],425),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],501),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],503),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 11, 10, 13, 12],499),([3, 5, 4, 0, 2, 1, 6, 7, 8, 9, 10, 11, 12, 13],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf220 : Covers (run (localCut 220)) := by
  have hc : (run (localCut 220)).length = witness220.length ∧
      ((run (localCut 220)).zipWith check witness220).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf220
end ShanDenseSemantics.FanoMinus.M2434Census
