import PaschLeftPart031

namespace ShanDenseSemantics.Pasch25U2W0Audit
open ShanDenseSearch
set_option maxHeartbeats 0
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
theorem groupLeft_bound : maxBlock inLeft (paschSlots []) (paschPartialSeed []) ≤ 4 := by
  rw [identifyStock, identifySeed, Leftproj0, Leftcase287]
  decide
#print axioms groupLeft_bound
end ShanDenseSemantics.Pasch25U2W0Audit
