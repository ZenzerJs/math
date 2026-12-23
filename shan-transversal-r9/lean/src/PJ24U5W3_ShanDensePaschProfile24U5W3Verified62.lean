import PJ24U5W3_ShanDensePasch24U5W3ShapeA62
import PJ24U5W3_ShanDensePasch24U5W3ShapeB62
import PJ24U5W3_ShanDensePasch24U5W3ShapeC62
import PJ24U5W3_ShanDensePasch24U5W3ShapeD62

namespace ShanDenseSemantics.PJ24U5W3
private theorem p24W3AllSeedCases {D : List Mask} (h : D ∈ paschThreeReps) :
    D = [100,137,146] ∨ D = [100,137,148] ∨ D = [100,137,194] ∨
    D = [100,140,161] ∨ D = [100,140,193] ∨ D = [100,140,208] ∨
    D = [137,146,164] ∨ D = [137,146,196] := by
  simpa [paschThreeReps] using h

private theorem p24W3Cover {H D E : List Mask} (h : PaschCompletion H D E)
    (hD : D ∈ paschThreeReps)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  rcases p24W3AllSeedCases hD with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.no24U5W3Pilot hw hv
  · exact h.no24U5W3Seed100137148 hw hv
  · exact h.no24U5W3Seed100137194 hw hv
  · exact h.no24U5W3C hw hv
  · exact h.no24U5W3A hw hv
  · exact h.no24U5W3B hw hv
  · exact h.no24U5W3D hw hv
  · obtain ⟨H',E',hNew,hC⟩ := h.p25ReanchorLast
    exact hNew.no24U5W3A ((hC true).trans hw) ((hC false).trans hv)

/-- Physical exclusion of the signed Pasch profile (m,u,w,v)=(24,5,3,12);
    no particular A-slot is assumed selected or absent. -/
theorem PaschCompletion.profile24_u5_w3 {H D E : List Mask}
    (h : PaschCompletion H D E) (hSub : D.Sublist paschPureADomain) (hLen : D.length = 3)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 3)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 12) : False := by
  obtain ⟨R,hR,H',E',hActual,hC⟩ := h.three_orbit_completion hSub hLen
  exact p24W3Cover hActual hR ((hC true).trans hw) ((hC false).trans hv)

#print axioms PaschCompletion.profile24_u5_w3
end ShanDenseSemantics.PJ24U5W3
