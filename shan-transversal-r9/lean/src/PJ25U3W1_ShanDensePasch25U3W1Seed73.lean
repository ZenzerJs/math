import PJ25U3W1_ShanDensePasch25U3W1Seed73R0
import PJ25U3W1_ShanDensePasch25U3W1Seed73R1

namespace ShanDenseSemantics.PJ25U3W1

theorem PaschCompletion.no25U3W1Seed73 {H E : List Mask} (h : PaschCompletion H [73] E)
    (hw : E.countP (fun t => hasTwoOn paschF t == true) = 1)
    (hv : E.countP (fun t => hasTwoOn paschF t == false) = 17) : False := by
  obtain ⟨Q,hQ,H',E',hNew,hSub,hw',hv'⟩ :=
    h.p25U3W1_CanonicalActual hw hv p25U3W1Seed73Len p25U3W1Seed73Checked
  simp only [p25U3W1Seed73Reps,List.mem_cons,List.not_mem_nil,or_false] at hQ
  rcases hQ with rfl|rfl
  · exact hNew.p25U3W1_73_R0Excluded hw' hv' hSub
  · exact hNew.p25U3W1_73_R1Excluded hw' hv' hSub

#print axioms PaschCompletion.no25U3W1Seed73
end ShanDenseSemantics.PJ25U3W1
