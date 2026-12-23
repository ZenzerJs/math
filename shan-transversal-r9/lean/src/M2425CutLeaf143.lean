import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness143 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf143 : Covers (run (localCut 143)) := by
  have hc : (run (localCut 143)).length = witness143.length ∧
      ((run (localCut 143)).zipWith check witness143).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf143
end ShanDenseSemantics.FanoMinus.M2425Census
