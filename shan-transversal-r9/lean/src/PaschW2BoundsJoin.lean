import PaschW2Normalize
import PaschW2Cut193_3080_4616
import PaschW2Cut193_3080_4624
import PaschW2Cut73_3073_4609
import PaschW2Cut73_3073_4610
import PaschW2Cut73_3073_4624
import PaschW2Cut73_3074_4610
import PaschW2Cut73_3074_4612
import PaschW2Cut73_3074_4624
namespace ShanDenseSemantics.PaschW2BoundsJoin
open ShanDenseSearch PaschU3Norm PaschW2Normalize
def remaining15 (d : Nat) : List (Nat × Nat) := if d=73 then [(3073, 4609), (3073, 4616), (3073, 4624)] else [(3073, 4609), (3073, 4616), (3080, 4616), (3080, 4624)]
theorem reduce15 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) (hv : 15 ≤ v) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ remaining15 d, ∃ K E',
      BBPhysical m 3 2 v K [d] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,r,hr,K,E',hp,he⟩ := physical_w2 h
  have memH : ∀ t ∈ [r.1,r.2], t ∈ K := by
    intro t ht
    exact hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  have ha := memH r.1 (by simp)
  have hb := memH r.2 (by simp)
  refine ⟨d,hd,r,?_,K,E',hp,he⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [(3073, 4609), (3073, 4610), (3073, 4616), (3073, 4624), (3074, 4610), (3074, 4612), (3074, 4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · have cut := PaschW2Cut.PaschW2Cut73_3073_4610.cap hp ha hb
      omega
    · decide +kernel
    · decide +kernel
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4610.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4612.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4624.cap hp ha hb
      omega
  · change r ∈ [(3073, 4609), (3073, 4616), (3080, 4616), (3080, 4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
#print axioms reduce15
def remaining16 (d : Nat) : List (Nat × Nat) := if d=73 then [(3073, 4616)] else [(3073, 4609), (3073, 4616)]
theorem reduce16 {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) (hv : 16 ≤ v) :
    ∃ d ∈ ([73,193] : List Nat), ∃ r ∈ remaining16 d, ∃ K E',
      BBPhysical m 3 2 v K [d] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [r.1,r.2] := by
  obtain ⟨d,hd,r,hr,K,E',hp,he⟩ := physical_w2 h
  have memH : ∀ t ∈ [r.1,r.2], t ∈ K := by
    intro t ht
    exact hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
  have ha := memH r.1 (by simp)
  have hb := memH r.2 (by simp)
  refine ⟨d,hd,r,?_,K,E',hp,he⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl
  · change r ∈ [(3073, 4609), (3073, 4610), (3073, 4616), (3073, 4624), (3074, 4610), (3074, 4612), (3074, 4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have cut := PaschW2Cut.PaschW2Cut73_3073_4609.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3073_4610.cap hp ha hb
      omega
    · decide +kernel
    · have cut := PaschW2Cut.PaschW2Cut73_3073_4624.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4610.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4612.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut73_3074_4624.cap hp ha hb
      omega
  · change r ∈ [(3073, 4609), (3073, 4616), (3080, 4616), (3080, 4624)] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · have cut := PaschW2Cut.PaschW2Cut193_3080_4616.cap hp ha hb
      omega
    · have cut := PaschW2Cut.PaschW2Cut193_3080_4624.cap hp ha hb
      omega
#print axioms reduce16
end ShanDenseSemantics.PaschW2BoundsJoin
