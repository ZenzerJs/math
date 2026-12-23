import PJ25U3W3_ShanDensePasch25U3W3Seed73Core

namespace ShanDenseSemantics.PJ25U3W3
open ShanDenseSearch
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem p25U3W3_73_R10_Raw :
    let old := p24U5Old [73] [3074,4610,8464]
    quickRun 4 old (slotFamily old paschA paschF) 0 15 = false := by decide +kernel

theorem PaschCompletion.p25U3W3_73_R10Excluded {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15)
    (hSub : ([3074,4610,8464] : List Mask) ⊆ E) : False := by
  exact p25U3W3_73Finish h hw hv (by decide +kernel) hSub (by decide +kernel) p25U3W3_73_R10_Raw

#print axioms PaschCompletion.p25U3W3_73_R10Excluded
end ShanDenseSemantics.PJ25U3W3
