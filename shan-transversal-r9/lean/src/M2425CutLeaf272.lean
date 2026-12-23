import M2425CutPinned
namespace ShanDenseSemantics.FanoMinus.M2425Census
def witness272 : List (List Label × Nat) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 45000 in
theorem leaf272 : Covers (run (localCut 272)) := by
  have hc : (run (localCut 272)).length = witness272.length ∧
      ((run (localCut 272)).zipWith check witness272).all id = true := by decide +kernel
  intro W hW
  exact cover_checked hc.1 hc.2 hW
#print axioms leaf272
end ShanDenseSemantics.FanoMinus.M2425Census
