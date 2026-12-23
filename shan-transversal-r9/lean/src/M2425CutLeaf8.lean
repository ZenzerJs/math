import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness8 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf8 : Covers (run (localCut 8)) := by
  have hc : (run (localCut 8)).length = witness8.length ∧
      ((run (localCut 8)).zipWith check witness8).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf8
end ShanDenseSemantics.FanoMinus.M2425Census
