import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness186 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf186 : Covers (run (localCut 186)) := by
  have hc : (run (localCut 186)).length = witness186.length ∧
      ((run (localCut 186)).zipWith check witness186).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf186
end ShanDenseSemantics.FanoMinus.M2425Census
