import BBDense14Witness
import PaschU2Top

namespace ShanDenseSemantics
theorem bb_u2_meets_A_bound {m w v : Nat} {H D E : List Mask}
    (h : BBPhysical m 2 w v H D E) : v ≤ 17 := by
  have hLen := h.pureCount
  have h0 : D.length = 0 := by omega
  obtain rfl : D = [] := List.eq_nil_iff_length_eq_zero.mpr h0
  have hp : Pasch25U2W0Audit.PaschCompletion H [] E :=
    ⟨h.nodup,h.triples,h.linear,h.noFour,h.residue,h.deg,h.perm,h.pureA,h.pureF⟩
  have hb := Pasch25U2W0Audit.actual_A_bound hp
  rw [h.countA] at hb
  exact hb

def bbRestAfterU2 : List BBProfile :=
  bbRest.filter (fun p => decide (¬ (p.2.1 = 2 ∧ 17 < p.2.2.2)))

theorem bbRestAfterU2_exact :
    bbRestAfterU2 = [(24,2,1,17),(24,2,2,16),(24,2,3,15),
    (24,3,1,16),(24,3,2,15),(24,3,3,14),(25,2,2,17),
    (25,2,3,16),(25,3,2,16)] := by decide +kernel

theorem bb_rest12_of_nine (nine : BBRows bbRestAfterU2) : BBRows bbRest := by
  intro m u w v hm H D E h
  by_cases hu : u = 2 ∧ 17 < v
  · obtain ⟨rfl,hv⟩ := hu
    have hb := bb_u2_meets_A_bound h
    omega
  · have hz : (m,u,w,v) ∈ bbRestAfterU2 := List.mem_filter.mpr ⟨hm,decide_eq_true hu⟩
    exact nine _ _ _ _ hz _ _ _ h
#print axioms bb_rest12_of_nine
end ShanDenseSemantics
