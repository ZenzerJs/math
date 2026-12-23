import W1_733073_0
import W1_733073_1
import W1_733073_2
import W1_733073_3
import W1_733073_4
namespace ShanDenseSemantics.PaschW1Cut73
open ShanDenseSearch
theorem cap_73_3073 {m u w v : Nat} {H E : List Mask} (h : BBPhysical m u w v H [73] E) (hv : 16 ≤ v) (hr : 3073 ∈ H) : False := by
  have hs : base733073 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hm | hm
    · exact h.perm.mem_iff.mp (List.mem_append_left _ hm)
    · simpa only [List.mem_singleton.mp hm] using hr
  by_cases h0 : 385 ∈ H
  · exact cert0 h hv (List.cons_subset.mpr ⟨h0,hs⟩)
  by_cases h1 : 641 ∈ H
  · exact cert1 h hv (List.cons_subset.mpr ⟨h1,hs⟩)
  by_cases h2 : 4225 ∈ H
  · exact cert2 h hv (List.cons_subset.mpr ⟨h2,hs⟩)
  by_cases h3 : 8321 ∈ H
  · exact cert3 h hv (List.cons_subset.mpr ⟨h3,hs⟩)
  apply cert4 h hv hs
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> assumption
theorem exclude_73_3073 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [73] E) (hr : 3073 ∈ H) : False :=
  cap_73_3073 h (by decide) hr
#print axioms cap_73_3073
#print axioms exclude_73_3073
end ShanDenseSemantics.PaschW1Cut73
