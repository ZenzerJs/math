import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness29 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf29 : Covers (run (localCut 29)) := by
  have hc : (run (localCut 29)).length = witness29.length ∧
      ((run (localCut 29)).zipWith check witness29).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf29
end ShanDenseSemantics.FanoMinus.M2425Census
