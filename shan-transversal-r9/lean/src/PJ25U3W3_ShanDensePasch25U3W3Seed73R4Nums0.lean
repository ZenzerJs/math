import PJ25U3W3_ShanDensePasch25U3W3Seed73Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_73_R4Suffix1042 :
    let old := p24U5Old [73] [3073,4610,8450,1042]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_73_R4Suffix1042

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_73_R4Suffix1090 :
    let old := p24U5Old [73] [3073,4610,8450,1090]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_73_R4Suffix1090

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_73_R4Suffix385 :
    let old := p24U5Old [73] [3073,4610,8450,385]
    quickRun 4 old (slotFamily old paschA paschF) 0 14 = false := by decide +kernel

#print axioms p25U3W3_73_R4Suffix385
end ShanDenseSemantics.PJ25U3W3
