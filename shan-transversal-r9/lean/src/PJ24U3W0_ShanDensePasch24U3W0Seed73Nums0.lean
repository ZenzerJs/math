import PJ24U3W0_ShanDensePasch24U3W0Core

namespace ShanDenseSemantics.PJ24U3W0
open ShanDenseSearch
open FanoMinus (rowPerm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p24U3W0_73_R0Suffix274 :
    let old := p24U5Old [73] [274]
    quickRun 4 old (slotFamily old paschA paschF) 0 16 = false := by decide +kernel

#print axioms p24U3W0_73_R0Suffix274
end ShanDenseSemantics.PJ24U3W0
