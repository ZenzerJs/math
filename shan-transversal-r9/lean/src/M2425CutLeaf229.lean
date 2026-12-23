import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness229 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf229 : Covers (run (localCut 229)) := by
  have hc : (run (localCut 229)).length = witness229.length ∧
      ((run (localCut 229)).zipWith check witness229).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf229
end ShanDenseSemantics.FanoMinus.M2425Census
