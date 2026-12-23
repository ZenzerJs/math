import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness0 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf0 : Covers (run (localCut 0)) := by
  have hc : (run (localCut 0)).length = witness0.length ∧
      ((run (localCut 0)).zipWith check witness0).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf0
end ShanDenseSemantics.FanoMinus.M2425Census
