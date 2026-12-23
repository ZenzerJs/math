import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness15 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf15 : Covers (run (localCut 15)) := by
  have hc : (run (localCut 15)).length = witness15.length ∧
      ((run (localCut 15)).zipWith check witness15).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf15
end ShanDenseSemantics.FanoMinus.M2425Census
