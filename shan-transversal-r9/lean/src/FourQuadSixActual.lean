import FQOrbitSixComplete
import FQSixPin0SrcComplete
import FQSixPin1SrcComplete
import FQSixPin2SrcComplete
import FQSixPin3SrcComplete
import FQSixPin4SrcComplete
import FQSixPin5SrcComplete
import FQSixPin6SrcComplete
import FQSixPin7SrcComplete
import FQSixPin8SrcComplete
import FQSixPin9SrcComplete
import FQSixPin10SrcComplete
import FQSixPin11SrcComplete
import FQSixPin12SrcComplete

set_option maxRecDepth 32768
set_option maxHeartbeats 0
namespace ShanRankNineArithmetic.B51Geometry.FourSix
open LoFaroGeometry B50Common MaskClause
theorem no_canonical_six (rows : List (List Nat)) (hs : AnchorSpec FQOrbitSix.canon rows) : False := by
  obtain ⟨r,hr,ss,hh,so,units⟩ := FQOrbitSix.normalized hs
  have cv : Covers FQOrbitSix.pool ss := covers_of_poolOK hh FQOrbitSix.completePool
  simp only [FQOrbitSix.reps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FQSixPin0.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin1.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin2.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin3.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin4.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin5.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin6.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin7.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin8.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin9.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin10.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin11.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩
  · exact FQSixPin12.noCtx ⟨hh,cv,by decide,by decide +kernel,so,units⟩

theorem physical_six_excluded {H : Hypergraph} (hH : H.Valid) (ht : H.Tau 9)
    (hm : H.m=26) (hd : H.maxDegree=4) {Q : List Nat} (hQ : QuadPacking H Q) (hQ4 : Q.length=4) :
    degreeCountOn (clear H Q) (clear H Q).vertices 3 ≠ 6 := by
  apply exclude_456_of_canonical_anchor_exclusion hH ht hm hd hQ hQ4 (by decide)
  intro c hc r hr
  have he : c = FQOrbitSix.canon := by simpa [canonicalModels,FQOrbitSix.canon] using hc
  subst c
  exact no_canonical_six r hr
#print no_canonical_six
#print physical_six_excluded
#print axioms physical_six_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix
