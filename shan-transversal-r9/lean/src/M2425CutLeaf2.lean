import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness2 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf2 : Covers (run (localCut 2)) := by
  have hc : (run (localCut 2)).length = witness2.length ∧
      ((run (localCut 2)).zipWith check witness2).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf2
end ShanDenseSemantics.FanoMinus.M2425Census
