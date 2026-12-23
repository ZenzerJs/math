import PaschW2BoundsJoin
import W273V15Cap
import W2193V15Cap
namespace ShanDenseSemantics.PaschW2V15Five
open ShanDenseSearch PaschW2BoundsJoin
def remain5 (d : Nat) : List (Nat × Nat) :=
  if d = 73 then [(3073,4616),(3073,4624)] else [(3073,4609),(3073,4616),(3080,4616)]
theorem reduce5 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) (hv : 15 ≤ v) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ remain5 d, ∃ K E',
      BBPhysical m 3 2 v K [d] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,r,hr,K,E',hp,he⟩ := reduce15 h hv
  have memH : ∀ t ∈ [r.1,r.2], t ∈ K := by
    intro t ht
    exact hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  have ha := memH r.1 (by simp)
  have hb := memH r.2 (by simp)
  refine ⟨d,hd,r,?_,K,E',hp,he⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [(3073,4609),(3073,4616),(3073,4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl
    · have hc := PaschW2D73V15.cap73 hp ha hb
      omega
    · decide +kernel
    · decide +kernel
  · change r ∈ [(3073,4609),(3073,4616),(3080,4616),(3080,4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · have hc := PaschW2D193V15.cap193 hp ha hb
      omega
#print axioms reduce5
end ShanDenseSemantics.PaschW2V15Five
