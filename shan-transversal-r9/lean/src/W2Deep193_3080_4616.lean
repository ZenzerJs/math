import W2Deep193_3080_4616L0
import W2Deep193_3080_4616L1
import W2Deep193_3080_4616L2
import W2Deep193_3080_4616L3
import W2Deep193_3080_4616L4
import W2Deep193_3080_4616L5
import W2Deep193_3080_4616L6
import W2Deep193_3080_4616L7
import W2Deep193_3080_4616L8
import W2Deep193_3080_4616L9
import W2Deep193_3080_4616L10
import W2Deep193_3080_4616L11
import W2Deep193_3080_4616L12
import W2Deep193_3080_4616L13
import W2Deep193_3080_4616L14
namespace ShanDenseSemantics.W2Deep193_3080_4616
open ShanDenseSearch PaschSplitCut
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def base := [3080,4616] ++ paschPartialSeed [193]
theorem cap {m v : Nat} {H E : List Mask} (h : BBPhysical m 3 2 v H [193] E)
    (ha : 3080 ∈ H) (hb : 4616 ∈ H) : v ≤ 14 := by
  have hs : base ⊆ H := List.append_subset.mpr ⟨(by simp [ha,hb]),fun _ ht => h.perm.mem_iff.mp (List.mem_append_left _ ht)⟩
  by_cases hpas265 : 265 ∈ H
  · have hs265 : (265::base) ⊆ H := List.cons_subset.mpr ⟨hpas265,hs⟩
    by_cases hpas324 : 324 ∈ H
    · apply L2.cap h (List.cons_subset.mpr ⟨hpas324,hs265⟩)
      simp
    by_cases hpas580 : 580 ∈ H
    · apply L3.cap h (List.cons_subset.mpr ⟨hpas580,hs265⟩)
      simp
    by_cases hpas1092 : 1092 ∈ H
    · apply L4.cap h (List.cons_subset.mpr ⟨hpas1092,hs265⟩)
      simp
    by_cases hpas2116 : 2116 ∈ H
    · apply L5.cap h (List.cons_subset.mpr ⟨hpas2116,hs265⟩)
      simp
    by_cases hpas4164 : 4164 ∈ H
    · apply L6.cap h (List.cons_subset.mpr ⟨hpas4164,hs265⟩)
      simp
    by_cases hpas8260 : 8260 ∈ H
    · apply L7.cap h (List.cons_subset.mpr ⟨hpas8260,hs265⟩)
      simp
    apply L1.cap h hs265
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas324
    · exact hpas580
    · exact hpas1092
    · exact hpas2116
    · exact hpas4164
    · exact hpas8260
  by_cases hpas8201 : 8201 ∈ H
  · have hs8201 : (8201::base) ⊆ H := List.cons_subset.mpr ⟨hpas8201,hs⟩
    by_cases hpas322 : 322 ∈ H
    · apply L9.cap h (List.cons_subset.mpr ⟨hpas322,hs8201⟩)
      simp
    by_cases hpas578 : 578 ∈ H
    · apply L10.cap h (List.cons_subset.mpr ⟨hpas578,hs8201⟩)
      simp
    by_cases hpas1090 : 1090 ∈ H
    · apply L11.cap h (List.cons_subset.mpr ⟨hpas1090,hs8201⟩)
      simp
    by_cases hpas2114 : 2114 ∈ H
    · apply L12.cap h (List.cons_subset.mpr ⟨hpas2114,hs8201⟩)
      simp
    by_cases hpas4162 : 4162 ∈ H
    · apply L13.cap h (List.cons_subset.mpr ⟨hpas4162,hs8201⟩)
      simp
    by_cases hpas8258 : 8258 ∈ H
    · apply L14.cap h (List.cons_subset.mpr ⟨hpas8258,hs8201⟩)
      simp
    apply L8.cap h hs8201
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hpas322
    · exact hpas578
    · exact hpas1090
    · exact hpas2114
    · exact hpas4162
    · exact hpas8258
  apply L0.cap h hs
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact hpas265
  · exact hpas8201
#print axioms cap
end ShanDenseSemantics.W2Deep193_3080_4616
