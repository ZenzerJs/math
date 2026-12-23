import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s55_3 : Plan := #[(11, #[0,0,0,0,2,11,0]),(13, #[0,0,3,0,0,7,0]),(14, #[0,0,0,0,0,4,0]),(4, #[5,0,0,0,0,0,6]),(2, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,8,0,0,0,0]),(1, #[0,0,9,0,0,0,10]),(4, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,14,0,0]),(14, #[0,0,0,0,13,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,15,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s55_3_yes : check 4 aDomains s55_3 16 0 [322,193,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_2_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [322,193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_3_yes
private def s55_5 : Plan := #[(14, #[0,0,0,0,2,9,0]),(12, #[0,0,0,0,0,3,0]),(11, #[0,4,0,0,0,0,0]),(4, #[5,7,0,0,0,0,0]),(1, #[0,0,0,0,0,6,0]),(10, #[0,0,0,0,0,0,0]),(5, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[10,15,0,0,0,0,0]),(11, #[0,11,0,0,13,0,0]),(12, #[0,0,0,12,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,0,14,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,16,0,0,0]),(2, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s55_5_yes : check 4 aDomains s55_5 16 0 [592,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_4_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [592,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_5_yes
private def s55_6 : Plan := #[(14, #[0,0,2,0,0,9,0]),(12, #[0,0,0,0,0,3,0]),(11, #[0,4,0,0,0,0,0]),(4, #[5,7,0,0,0,0,0]),(2, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[0,10,0,0,0,0,0]),(12, #[0,0,0,11,0,0,0]),(2, #[0,0,12,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s55_6_yes : check 4 aDomains s55_6 16 0 [2128,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_4_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_6_yes
private def s55_7 : Plan := #[(14, #[0,0,2,0,13,0,0]),(11, #[0,3,0,0,7,0,0]),(12, #[0,0,0,4,0,0,0]),(1, #[0,0,5,0,0,0,0]),(2, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,8,0,11,0,0,0]),(4, #[9,0,0,0,0,0,0]),(1, #[0,0,0,10,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,12,0,0,0,0,0]),(0, #[0,0,0,0,0,0,0]),(11, #[0,14,0,0,0,0,0]),(12, #[0,0,0,15,0,0,0]),(1, #[0,0,16,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s55_7_yes : check 4 aDomains s55_7 16 0 [4176,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_4_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4176,8258,193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_7_yes
private theorem s55_2_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_4_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_4_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s55_4_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8258,193,2305,2568,6146,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private theorem s55_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [193,2305,2568,6146,7,56,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,2568,6146,7,56,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_2_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [193,2305,2568,6146,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,2568,6146,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,2568,6146,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,2568,6146,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,2568,6146,7,56,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,2568,6146,7,56,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,2568,6146,7,56,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,2568,6146,7,56,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_2_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s55_9 : Plan := #[(14, #[0,0,0,0,0,2,0]),(11, #[3,11,0,0,0,0,0]),(7, #[0,4,0,0,0,0,8]),(2, #[5,0,0,0,0,0,0]),(1, #[0,0,0,0,0,6,0]),(6, #[0,0,7,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,9,0,0,0]),(1, #[0,0,0,0,0,10,0]),(8, #[0,0,0,0,0,0,0]),(7, #[12,0,0,0,0,0,17]),(2, #[13,0,0,0,0,0,0]),(1, #[0,0,0,0,0,14,0]),(6, #[0,15,0,0,0,0,0]),(12, #[0,0,0,16,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,18]),(1, #[0,0,0,0,0,19,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s55_9_yes : check 4 aDomains s55_9 16 0 [2128,577,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_8_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,577,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_9_yes
private def s55_10 : Plan := #[(14, #[0,0,0,0,2,0,0]),(11, #[3,11,0,0,0,0,0]),(7, #[0,4,0,0,0,0,8]),(1, #[5,0,0,0,0,0,0]),(2, #[0,0,0,0,0,6,0]),(5, #[0,0,7,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(1, #[0,0,0,9,0,0,0]),(2, #[0,0,0,0,0,10,0]),(8, #[0,0,0,0,0,0,0]),(7, #[12,0,0,0,0,0,17]),(1, #[13,0,0,0,0,0,0]),(2, #[0,0,0,0,0,14,0]),(5, #[0,15,0,0,0,0,0]),(12, #[0,0,0,16,0,0,0]),(4, #[0,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,18]),(2, #[0,0,0,0,0,19,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s55_10_yes : check 4 aDomains s55_10 16 0 [4176,577,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_8_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4176,577,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_10_yes
private theorem s55_1_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [577,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [577,2305,2568,6146,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,2305,2568,6146,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [577,2305,2568,6146,7,56,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,2305,2568,6146,7,56,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [577,2305,2568,6146,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,2305,2568,6146,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [577,2305,2568,6146,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,2305,2568,6146,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_8_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s55_8_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [577,2305,2568,6146,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,2305,2568,6146,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private def s55_11 : Plan := #[(13, #[0,0,2,0,4,0,0]),(14, #[0,0,0,0,3,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s55_11_yes : check 4 aDomains s55_11 16 0 [4161,2305,2568,6146,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s55_1_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4161,2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s55_11_yes
theorem excluded55 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,2568,6146,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s55_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,2568,6146,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,2568,6146,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_1_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,2568,6146,7,56,896,3200,12416,5376] 1089 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,2568,6146,7,56,896,3200,12416,5376] 1089 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,2568,6146,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,2568,6146,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · exact s55_1_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,2568,6146,7,56,896,3200,12416,5376] 8257 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,2568,6146,7,56,896,3200,12416,5376] 8257 = false := by decide +kernel
    simp [hn] at hy
#print axioms excluded55
end ShanDenseSearch.FanoMRV
