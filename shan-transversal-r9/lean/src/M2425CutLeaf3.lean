import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness3 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf3 : Covers (run (localCut 3)) := by
  have hc : (run (localCut 3)).length = witness3.length ∧
      ((run (localCut 3)).zipWith check witness3).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf3
end ShanDenseSemantics.FanoMinus.M2425Census
