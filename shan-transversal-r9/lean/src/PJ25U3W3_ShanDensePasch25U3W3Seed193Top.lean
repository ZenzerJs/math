import PJ25U3W3_ShanDensePasch25U3W3Seed193R3
import PJ25U3W3_ShanDensePasch25U3W3Seed193R1
import PJ25U3W3_ShanDensePasch25U3W3Seed193Easy
import PJ25U3W3_ShanDensePasch25U3W3Seed193Cover

namespace ShanDenseSemantics.PJ25U3W3

/-- Excludes the actual [193] seed in the signed (25,3,3,15) Pasch profile. -/
theorem PaschCompletion.no25U3W3Seed193 {H E : List Mask}
    (h : PaschCompletion H [193] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 15) : False := by
  obtain ⟨Q,hQ,H',E',hNew,hSub,hw',hv'⟩ := h.p25U3W3Seed193Capacity hw hv
  simp only [p25U3W3_193Survivors,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl|rfl|rfl|rfl
  · exact hNew.p25U3W3_193_R0Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R1Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R2Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R3Excluded hw' hv' hSub
  · exact hNew.p25U3W3_193_R4Excluded hw' hv' hSub

#print axioms PaschCompletion.no25U3W3Seed193
end ShanDenseSemantics.PJ25U3W3
