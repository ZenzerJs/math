import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness4 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf4 : Covers (run (localCut 4)) := by
  have hc : (run (localCut 4)).length = witness4.length ∧
      ((run (localCut 4)).zipWith check witness4).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf4
end ShanDenseSemantics.FanoMinus.M2425Census
