import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness315 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf315 : Covers (run (localCut 315)) := by
  have hc : (run (localCut 315)).length = witness315.length ∧
      ((run (localCut 315)).zipWith check witness315).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf315
end ShanDenseSemantics.FanoMinus.M2425Census
