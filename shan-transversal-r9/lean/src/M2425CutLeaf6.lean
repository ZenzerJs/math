import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness6 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf6 : Covers (run (localCut 6)) := by
  have hc : (run (localCut 6)).length = witness6.length ∧
      ((run (localCut 6)).zipWith check witness6).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf6
end ShanDenseSemantics.FanoMinus.M2425Census
