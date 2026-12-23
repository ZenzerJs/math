import PJ25U3W3_ShanDensePasch25U3W3Seed193Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
open FanoMinus (rowPerm)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_193_R3A1034Suffix2128 :
    let old := p24U5Old [193] [3073,4616,8464,1034,2128]
    quickRun 4 old (slotFamily old paschA paschF) 0 13 = false := by decide +kernel

#print axioms p25U3W3_193_R3A1034Suffix2128
end ShanDenseSemantics.PJ25U3W3
