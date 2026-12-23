import PaschW2V15Five
import W2Deep73_3073_4624
import W2Deep193_3080_4616
import W273Endpoint
namespace ShanDenseSemantics.PaschW2V15Two
open ShanDenseSearch PaschW2V15Five

theorem reduce_to_two {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) (hv : 15 ≤ v) :
    ∃ r ∈ ([(3073,4609),(3073,4616)] : List (Nat × Nat)), ∃ K E',
      BBPhysical m 3 2 v K [193] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,r,hr,K,E',hp,he⟩ := reduce5 h hv
  have memH : ∀ t ∈ [r.1,r.2], t ∈ K := by
    intro t ht
    exact hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  have ha := memH r.1 (by simp)
  have hb := memH r.2 (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [(3073,4616),(3073,4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · have hc := PaschW273Cert15.physical_cap_of_mem hp ha hb
      omega
    · have hc := W2Deep73_3073_4624.cap hp ha hb
      omega
  · change r ∈ [(3073,4609),(3073,4616),(3080,4616)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact ⟨(3073,4609),by decide,K,E',hp,he⟩
    · exact ⟨(3073,4616),by decide,K,E',hp,he⟩
    · have hc := W2Deep193_3080_4616.cap hp ha hb
      omega

#print axioms reduce_to_two
end ShanDenseSemantics.PaschW2V15Two
