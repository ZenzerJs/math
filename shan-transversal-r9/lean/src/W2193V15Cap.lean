import W2193V15Branch0
import W2193V15Branch1
import W2193V15Branch2
import W2193V15Branch3
import W2193V15Branch4
import W2193V15Branch5
import W2193V15Branch6
namespace ShanDenseSemantics.PaschW2D193V15
open ShanDenseSearch
theorem cap193 {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (ha : 3080 ∈ H) (hb : 4624 ∈ H) : v ≤ 14 := by
  have hs : ([3080,4624] ++ paschPartialSeed [193] : List Mask) ⊆ H := by
    intro t ht
    rcases List.mem_append.mp ht with hh|hh
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
      rcases hh with rfl|rfl <;> assumption
    · exact h.perm.mem_iff.mp (List.mem_append_left _ hh)
  by_cases h0 : 322 ∈ H
  · exact B0.cap h (List.cons_subset.mpr ⟨h0,hs⟩) (by simp)
  by_cases h1 : 578 ∈ H
  · exact B1.cap h (List.cons_subset.mpr ⟨h1,hs⟩) (by simp)
  by_cases h2 : 1090 ∈ H
  · exact B2.cap h (List.cons_subset.mpr ⟨h2,hs⟩) (by simp)
  by_cases h3 : 2114 ∈ H
  · exact B3.cap h (List.cons_subset.mpr ⟨h3,hs⟩) (by simp)
  by_cases h4 : 4162 ∈ H
  · exact B4.cap h (List.cons_subset.mpr ⟨h4,hs⟩) (by simp)
  by_cases h5 : 8258 ∈ H
  · exact B5.cap h (List.cons_subset.mpr ⟨h5,hs⟩) (by simp)
  apply B6.cap h hs
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
#print axioms cap193
end ShanDenseSemantics.PaschW2D193V15
