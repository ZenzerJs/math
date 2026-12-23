import FQOrbitPencilComplete
import FQPencilPin0SrcComplete
import FQPencilPin1SrcComplete
import FQPencilPin2SrcComplete
import FQPencilPin3SrcComplete
import FQPencilPin4SrcComplete
set_option autoImplicit false
namespace ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
/-- No four-pen pencil residual model realizes the exact physical anchor data.
This is one of THREE canonical models when the residual triple count is four. -/
theorem pencil_excluded (rs : List (List Nat)) : ¬ AnchorSpec [7,25,97,385] rs := by
  intro raw
  obtain ⟨r,hr,ss,hs,so,chosenPins⟩ := FQOrbitPencil.normalized raw
  simp only [FQOrbitPencil.reps,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact FQPencilPin0.noCtx ⟨hs,covers_of_poolOK hs FQPencilPin0.actualPool,by decide,by decide,so,chosenPins⟩
  · exact FQPencilPin1.noCtx ⟨hs,covers_of_poolOK hs FQPencilPin1.actualPool,by decide,by decide,so,chosenPins⟩
  · exact FQPencilPin2.noCtx ⟨hs,covers_of_poolOK hs FQPencilPin2.actualPool,by decide,by decide,so,chosenPins⟩
  · exact FQPencilPin3.noCtx ⟨hs,covers_of_poolOK hs FQPencilPin3.actualPool,by decide,by decide,so,chosenPins⟩
  · exact FQPencilPin4.noCtx ⟨hs,covers_of_poolOK hs FQPencilPin4.actualPool,by decide,by decide,so,chosenPins⟩
#print axioms pencil_excluded
end ShanRankNineArithmetic.B51Geometry.FourSix.MaskClause
