import W1_733074_0
import W1_733074_1
import W1_733074_2
import W1_733074_3
import W1_733074_4
import W1_733074_5
import W1_733074_6

namespace ShanDenseSemantics.PaschW1Normalize
open ShanDenseSearch

/-- All cases for the A-pair 0,4 are impossible: any one of its six assignments,
    or absence of the pair entirely. Each branch has an exact checked fractional
    incompatibility-clique upper bound below 16 A-edges. -/
theorem exclude_73_3074 {H E : List Mask} (h : BBPhysical 24 3 1 16 H [73] E)
    (hr : 3074 ∈ H) : False := by
  have hs : base733074 ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hm | hm
    · exact h.perm.mem_iff.mp (List.mem_append_left _ hm)
    · simpa only [List.mem_singleton.mp hm] using hr
  by_cases h0 : 273 ∈ H
  · exact w1cert0 h (List.cons_subset.mpr ⟨h0,hs⟩)
  by_cases h1 : 529 ∈ H
  · exact w1cert1 h (List.cons_subset.mpr ⟨h1,hs⟩)
  by_cases h2 : 1041 ∈ H
  · exact w1cert2 h (List.cons_subset.mpr ⟨h2,hs⟩)
  by_cases h3 : 2065 ∈ H
  · exact w1cert3 h (List.cons_subset.mpr ⟨h3,hs⟩)
  by_cases h4 : 4113 ∈ H
  · exact w1cert4 h (List.cons_subset.mpr ⟨h4,hs⟩)
  by_cases h5 : 8209 ∈ H
  · exact w1cert5 h (List.cons_subset.mpr ⟨h5,hs⟩)
  apply w1cert6 h hs
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

#print axioms exclude_73_3074
end ShanDenseSemantics.PaschW1Normalize
