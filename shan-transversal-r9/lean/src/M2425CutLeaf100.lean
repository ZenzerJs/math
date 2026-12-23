import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness100 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf100 : Covers (run (localCut 100)) := by
  have hc : (run (localCut 100)).length = witness100.length ∧
      ((run (localCut 100)).zipWith check witness100).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf100
end ShanDenseSemantics.FanoMinus.M2425Census
