import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness57 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf57 : Covers (run (localCut 57)) := by
  have hc : (run (localCut 57)).length = witness57.length ∧
      ((run (localCut 57)).zipWith check witness57).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf57
end ShanDenseSemantics.FanoMinus.M2425Census
