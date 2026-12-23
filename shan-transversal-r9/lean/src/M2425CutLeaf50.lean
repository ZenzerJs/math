import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness50 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf50 : Covers (run (localCut 50)) := by
  have hc : (run (localCut 50)).length = witness50.length ∧
      ((run (localCut 50)).zipWith check witness50).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf50
end ShanDenseSemantics.FanoMinus.M2425Census
