import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness7 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf7 : Covers (run (localCut 7)) := by
  have hc : (run (localCut 7)).length = witness7.length ∧
      ((run (localCut 7)).zipWith check witness7).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf7
end ShanDenseSemantics.FanoMinus.M2425Census
