import W2Deep73_3073_4624L0
import W2Deep73_3073_4624L1
import W2Deep73_3073_4624L2
import W2Deep73_3073_4624L3
import W2Deep73_3073_4624L4
import W2Deep73_3073_4624L5
import W2Deep73_3073_4624L6
import W2Deep73_3073_4624L7
import W2Deep73_3073_4624L8
import W2Deep73_3073_4624L9
import W2Deep73_3073_4624L10
import W2Deep73_3073_4624L11
import W2Deep73_3073_4624L12
namespace ShanDenseSemantics.W2Deep73_3073_4624
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def base := [3073,4624] ++ paschPartialSeed [73]
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [73] E)
    (ha : 3073 ∈ H) (hb : 4624 ∈ H) : v ≤ 14 := by
  have hs : base ⊆ H := List.append_subset.mpr ⟨(by simp [ha,hb]),fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)⟩
  by_cases hpas392 : 392 ∈ H
  · apply L7.cap h (List.cons_subset.mpr ⟨hpas392,hs⟩)
    simp
  by_cases hpas648 : 648 ∈ H
  · apply L8.cap h (List.cons_subset.mpr ⟨hpas648,hs⟩)
    simp
  by_cases hpas1160 : 1160 ∈ H
  · apply L9.cap h (List.cons_subset.mpr ⟨hpas1160,hs⟩)
    simp
  by_cases hpas2184 : 2184 ∈ H
  · apply L10.cap h (List.cons_subset.mpr ⟨hpas2184,hs⟩)
    simp
  by_cases hpas4232 : 4232 ∈ H
  · apply L11.cap h (List.cons_subset.mpr ⟨hpas4232,hs⟩)
    simp
  by_cases hpas8328 : 8328 ∈ H
  · apply L12.cap h (List.cons_subset.mpr ⟨hpas8328,hs⟩)
    simp
  by_cases hpas322 : 322 ∈ H
  · apply L1.cap h (List.cons_subset.mpr ⟨hpas322,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  by_cases hpas578 : 578 ∈ H
  · apply L2.cap h (List.cons_subset.mpr ⟨hpas578,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  by_cases hpas1090 : 1090 ∈ H
  · apply L3.cap h (List.cons_subset.mpr ⟨hpas1090,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  by_cases hpas2114 : 2114 ∈ H
  · apply L4.cap h (List.cons_subset.mpr ⟨hpas2114,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  by_cases hpas4162 : 4162 ∈ H
  · apply L5.cap h (List.cons_subset.mpr ⟨hpas4162,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  by_cases hpas8258 : 8258 ∈ H
  · apply L6.cap h (List.cons_subset.mpr ⟨hpas8258,hs⟩)
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas392
    · exact hpas648
    · exact hpas1160
    · exact hpas2184
    · exact hpas4232
    · exact hpas8328
  apply L0.cap h hs
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact hpas392
  · exact hpas648
  · exact hpas1160
  · exact hpas2184
  · exact hpas4232
  · exact hpas8328
  · exact hpas322
  · exact hpas578
  · exact hpas1090
  · exact hpas2114
  · exact hpas4162
  · exact hpas8258
#print axioms cap
end ShanDenseSemantics.W2Deep73_3073_4624
