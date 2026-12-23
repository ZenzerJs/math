import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness110 : List (List Label × Nat) := [([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],428),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],429),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],430),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],426),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],427),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],431),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],424),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],421),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],422),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],423),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],425),([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 11, 10, 12, 13],499),([3, 4, 5, 0, 1, 2, 6, 7, 11, 10, 9, 8, 12, 13],501),([0, 1, 2, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13],503),([0, 1, 2, 3, 4, 5, 6, 7, 9, 8, 10, 11, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf110 : Covers (run (localCut 110)) := by
  have hc : (run (localCut 110)).length = witness110.length ∧
      ((run (localCut 110)).zipWith check witness110).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf110
end ShanDenseSemantics.FanoMinus.M2434Census
