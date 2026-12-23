import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness36 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf36 : Covers (run (localCut 36)) := by
  have hc : (run (localCut 36)).length = witness36.length ∧
      ((run (localCut 36)).zipWith check witness36).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf36
end ShanDenseSemantics.FanoMinus.M2425Census
