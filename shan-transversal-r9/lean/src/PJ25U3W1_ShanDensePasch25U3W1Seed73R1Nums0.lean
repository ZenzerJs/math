import PJ25U3W1_ShanDensePasch25U3W1Core

namespace ShanDenseSemantics.PJ25U3W1
open ShanDenseSearch
open FanoMinus (rowPerm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W1_73_R1Suffix386 :
    let old := p24U5Old [73] [3074,386]
    quickRun 4 old (slotFamily old paschA paschF) 0 16 = false := by decide +kernel

#print axioms p25U3W1_73_R1Suffix386

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W1_73_R1Suffix276 :
    let old := p24U5Old [73] [3074,276]
    quickRun 4 old (slotFamily old paschA paschF) 0 16 = false := by decide +kernel

#print axioms p25U3W1_73_R1Suffix276

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W1_73_R1Suffix1044 :
    let old := p24U5Old [73] [3074,1044]
    quickRun 4 old (slotFamily old paschA paschF) 0 16 = false := by decide +kernel

#print axioms p25U3W1_73_R1Suffix1044
end ShanDenseSemantics.PJ25U3W1
