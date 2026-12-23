import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness1 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf1 : Covers (run (localCut 1)) := by
  have hc : (run (localCut 1)).length = witness1.length ∧
      ((run (localCut 1)).zipWith check witness1).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf1
end ShanDenseSemantics.FanoMinus.M2425Census
