import PJ25U3W3_ShanDensePasch25U3W3Seed73R0
import PJ25U3W3_ShanDensePasch25U3W3Seed73R7
import PJ25U3W3_ShanDensePasch25U3W3Seed73R9
import PJ25U3W3_ShanDensePasch25U3W3Seed73R10
import PJ25U3W3_ShanDensePasch25U3W3Seed73R4
import PJ25U3W3_ShanDensePasch25U3W3Seed73R6
import PJ25U3W3_ShanDensePasch25U3W3Seed73R1
import PJ25U3W3_ShanDensePasch25U3W3Seed73R8
import PJ25U3W3_ShanDensePasch25U3W3Seed73R3
import PJ25U3W3_ShanDensePasch25U3W3Seed73R2
import PJ25U3W3_ShanDensePasch25U3W3Seed73R5
import PJ25U3W3_ShanDensePasch25U3W3Seed73Cover

namespace ShanDenseSemantics.PJ25U3W3

/-- Excludes the actual [73] seed in the signed (25,3,3,15) Pasch profile. -/
theorem PaschCompletion.no25U3W3Seed73 {H E : List Mask}
    (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨Q,hQ,H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3Seed73Capacity hw hv
  simp only [p25U3W3_73Survivors,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_73_R0Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R1Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R2Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R3Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R4Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R5Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R6Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R7Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R8Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R9Excluded hw' hv' hSub
  · exact hNew.p25U3W3_73_R10Excluded hw' hv' hSub

#print axioms PaschCompletion.no25U3W3Seed73
end ShanDenseSemantics.PJ25U3W3
