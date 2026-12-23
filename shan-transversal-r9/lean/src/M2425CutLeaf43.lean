import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness43 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf43 : Covers (run (localCut 43)) := by
  have hc : (run (localCut 43)).length = witness43.length ∧
      ((run (localCut 43)).zipWith check witness43).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf43
end ShanDenseSemantics.FanoMinus.M2425Census
