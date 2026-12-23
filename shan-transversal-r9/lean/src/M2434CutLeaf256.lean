import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness256 : List (List Label × Nat) := [([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],426),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],427),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],428),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],429),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],430),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],431),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],421),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],422),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],423),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],424),([0, 1, 2, 3, 4, 5, 6, 7, 11, 10, 9, 8, 12, 13],425),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],501),([3, 5, 4, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],503),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 11, 10, 12, 13],499),([3, 4, 5, 0, 1, 2, 6, 7, 9, 8, 10, 11, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf256 : Covers (run (localCut 256)) := by
  have hc : (run (localCut 256)).length = witness256.length ∧
      ((run (localCut 256)).zipWith check witness256).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf256
end ShanDenseSemantics.FanoMinus.M2434Census
