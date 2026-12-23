import M2434CutPinned
namespace ShanDenseSemantics.FanoMinus.M2434Census
def witness300 : List (List Label × Nat) := [([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],426),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],427),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],428),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],430),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],429),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],431),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],421),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],423),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],422),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],424),([0, 2, 1, 3, 5, 4, 6, 7, 11, 10, 9, 8, 12, 13],425),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],501),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],503),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 11, 10, 12, 13],499),([3, 5, 4, 0, 2, 1, 6, 7, 9, 8, 10, 11, 13, 12],504)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf300 : Covers (run (localCut 300)) := by
  have hc : (run (localCut 300)).length = witness300.length ∧
      ((run (localCut 300)).zipWith check witness300).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf300
end ShanDenseSemantics.FanoMinus.M2434Census
