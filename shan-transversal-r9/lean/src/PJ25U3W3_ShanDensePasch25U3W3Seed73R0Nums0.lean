import PJ25U3W3_ShanDensePasch25U3W3Seed73Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_73_R0Suffix322 :
    let old := p24U5Old [73] [3073,4609,8449,322]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_73_R0Suffix322
end ShanDenseSemantics.PJ25U3W3
