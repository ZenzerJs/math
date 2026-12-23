import PaschW2V15Two
import W2DBFinal
namespace ShanDenseSemantics.PaschW2V15Last
open ShanDenseSearch
theorem reduce_to_last {m v : Nat} {H D E : List Mask} (h : BBPhysical m 3 2 v H D E) (hv : 15 ≤ v) :
    ∃ K E', BBPhysical m 3 2 v K [193] E' ∧ (E'.filter (hasTwoOn paschF)).Perm [3073,4616] := by
  obtain ⟨r,hr,K,E',hp,he⟩ := PaschW2V15Two.reduce_to_two h hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · have hh (t : Mask) (ht : t ∈ [3073,4609]) : t ∈ K :=
      hp.perm.mem_iff.mp (List.mem_append_right _ (List.mem_filter.mp (he.mem_iff.mpr ht)).1)
    exact False.elim (D193b.excluded hp (hh 3073 (by decide)) (hh 4609 (by decide)) hv)
  · exact ⟨K,E',hp,he⟩
#print axioms reduce_to_last
end ShanDenseSemantics.PaschW2V15Last
