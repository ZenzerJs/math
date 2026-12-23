import BBDense14U2Adapter
namespace ShanDenseSemantics

def PaschClosedU2Eq17 : Prop :=
  ∀ {m w : Nat} {H D E : List Nat}, BBPhysical m 2 w 17 H D E → False

theorem bb_u2_A_cap16_of_v17 (closed17 : PaschClosedU2Eq17)
    {m w v : Nat} {H D E : List Nat} (h : BBPhysical m 2 w v H D E) : v ≤ 16 := by
  have h17 := bb_u2_meets_A_bound h
  by_cases hn : v ≤ 16
  · exact hn
  · 
    have hv : v = 17 := by omega
    subst v
    exact False.elim (closed17 h)

def bbRestAfterU2Cap16 : List BBProfile :=
  bbRest.filter (fun p => decide (¬ (p.2.1 = 2 ∧ 16 < p.2.2.2)))

theorem bbRestAfterU2Cap16_exact :
    bbRestAfterU2Cap16 = [(24,2,2,16),(24,2,3,15),
      (24,3,1,16),(24,3,2,15),(24,3,3,14),(25,2,3,16),(25,3,2,16)] := by
  decide +kernel

theorem bb_rest12_of_seven_of_v17 (closed17 : PaschClosedU2Eq17)
    (seven : BBRows bbRestAfterU2Cap16) : BBRows bbRest := by
  intro m u w v hm H D E h
  by_cases hu : u = 2 ∧ 16 < v
  · obtain ⟨rfl,hv⟩ := hu
    have hb := bb_u2_A_cap16_of_v17 closed17 h
    omega
  · have hz : (m,u,w,v) ∈ bbRestAfterU2Cap16 := List.mem_filter.mpr ⟨hm,decide_eq_true hu⟩
    exact seven _ _ _ _ hz _ _ _ h

#print axioms bb_rest12_of_seven_of_v17
end ShanDenseSemantics
