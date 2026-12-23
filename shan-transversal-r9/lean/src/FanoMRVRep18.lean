import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s18_3 : Plan := #[(13, #[0,2,0,0,0,0,4]),(14, #[0,0,0,0,0,0,3]),(11, #[0,0,0,0,0,0,0]),(14, #[0,5,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s18_3_yes : check 4 aDomains s18_3 16 0 [2114,193,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_2_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_3_yes
private def s18_5 : Plan := #[(14, #[0,0,0,0,2,0,10]),(11, #[0,0,0,0,0,0,3]),(12, #[0,0,4,6,0,0,0]),(6, #[5,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[7,0,0,9,0,0,0]),(0, #[0,0,0,0,0,8,0]),(5, #[0,0,0,0,0,0,0]),(0, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,11,0,0]),(12, #[0,0,12,14,0,0,0]),(2, #[0,0,13,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,15,0,0,16,0]),(5, #[0,0,0,0,0,0,0]),(0, #[0,0,17,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
private theorem s18_5_yes : check 4 aDomains s18_5 16 0 [336,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_4_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_5_yes
private def s18_6 : Plan := #[(14, #[0,2,0,0,0,0,10]),(11, #[0,0,0,0,0,0,3]),(5, #[4,0,0,8,0,0,0]),(12, #[0,0,5,6,0,0,0]),(2, #[0,0,0,0,0,0,0]),(0, #[0,0,0,0,0,7,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,9,0,0,0]),(0, #[0,0,0,0,0,0,0]),(11, #[0,11,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s18_6_yes : check 4 aDomains s18_6 16 0 [2128,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_4_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_6_yes
private def s18_7 : Plan := #[(14, #[0,2,0,0,8,0,0]),(11, #[0,0,0,0,3,0,0]),(1, #[0,0,4,0,0,5,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,6,0,0,0]),(4, #[7,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s18_7_yes : check 4 aDomains s18_7 16 0 [8272,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_4_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8272,4162,193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_7_yes
private theorem s18_2_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_4_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_4_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,2305,8450,10248,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_4_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private theorem s18_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [193,2305,8450,10248,7,56,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,8450,10248,7,56,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,8450,10248,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,8450,10248,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,8450,10248,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,8450,10248,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,2305,8450,10248,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,8450,10248,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_2_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_2_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [193,2305,8450,10248,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,2305,8450,10248,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s18_10 : Plan := #[(14, #[0,0,0,0,2,0,10]),(11, #[0,0,0,0,0,0,3]),(12, #[0,0,4,0,0,6,0]),(6, #[0,0,5,0,0,0,0]),(0, #[0,0,0,0,0,0,0]),(6, #[0,0,7,8,0,0,0]),(1, #[0,0,0,0,0,0,0]),(0, #[9,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,11,0,0]),(12, #[0,0,12,0,0,14,0]),(2, #[13,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[15,0,0,0,0,17,0]),(0, #[0,0,16,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s18_10_yes : check 4 aDomains s18_10 16 0 [336,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_9_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_10_yes
private def s18_11 : Plan := #[(14, #[0,2,0,0,0,0,8]),(11, #[0,0,0,0,0,0,3]),(5, #[0,0,4,5,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,6,0]),(0, #[7,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s18_11_yes : check 4 aDomains s18_11 16 0 [2128,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_9_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_11_yes
private def s18_12 : Plan := #[(14, #[0,2,0,0,10,0,0]),(11, #[0,0,0,0,3,0,0]),(1, #[4,0,0,0,0,8,0]),(12, #[0,0,5,0,0,6,0]),(6, #[0,0,0,0,0,0,0]),(0, #[0,0,7,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,9,0]),(4, #[0,0,0,0,0,0,0]),(11, #[0,11,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
private theorem s18_12_yes : check 4 aDomains s18_12 16 0 [8272,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_9_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8272,194,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_12_yes
private theorem s18_8_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_9_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_9_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_9_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s18_13 : Plan := #[(13, #[0,2,0,0,0,0,11]),(14, #[0,0,0,0,0,0,3]),(11, #[4,0,0,0,0,0,0]),(5, #[5,0,0,9,0,0,0]),(6, #[0,0,0,6,0,0,0]),(8, #[0,7,0,0,0,0,0]),(12, #[0,0,0,0,0,8,0]),(1, #[0,0,0,0,0,0,0]),(6, #[10,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,12,0,0,0,0,0]),(11, #[13,0,0,0,0,0,0]),(5, #[14,0,0,16,0,0,0]),(6, #[0,0,0,15,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[17,0,0,0,0,0,0]),(12, #[0,0,0,0,0,18,0]),(2, #[0,0,0,0,0,0,0])]
private theorem s18_13_yes : check 4 aDomains s18_13 16 0 [2114,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_8_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_13_yes
private def s18_16 : Plan := #[(12, #[2,0,9,0,0,0,0]),(11, #[0,0,0,0,0,0,3]),(0, #[0,0,4,0,0,7,0]),(4, #[0,0,0,5,0,0,0]),(6, #[0,0,6,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(11, #[10,0,0,0,0,0,12]),(6, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(0, #[13,0,0,0,0,15,0]),(4, #[0,0,0,14,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[16,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
private theorem s18_16_yes : check 4 aDomains s18_16 16 0 [2144,336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_15_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2144,336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_16_yes
private def s18_17 : Plan := #[(12, #[2,0,9,0,0,0,0]),(11, #[0,0,0,0,3,0,0]),(0, #[0,0,4,0,0,6,0]),(4, #[0,0,0,5,0,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[7,0,0,0,0,0,0]),(2, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(11, #[10,0,0,0,12,0,0]),(2, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(0, #[13,0,0,0,0,15,0]),(4, #[0,0,0,14,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[16,0,0,0,0,0,0]),(4, #[0,0,0,17,0,0,0]),(1, #[0,0,0,0,0,0,0])]
private theorem s18_17_yes : check 4 aDomains s18_17 16 0 [8288,336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_15_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8288,336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_17_yes
private theorem s18_14_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 14 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_15_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_15_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s18_18 : Plan := #[(14, #[0,2,0,0,0,0,18]),(12, #[3,0,10,0,0,0,0]),(11, #[0,0,0,0,0,0,4]),(0, #[0,0,5,0,0,8,0]),(4, #[0,0,0,6,0,0,0]),(5, #[0,0,7,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[9,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(11, #[11,0,0,0,0,0,13]),(5, #[12,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(0, #[14,0,0,0,0,16,0]),(4, #[0,0,0,15,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[17,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,19,0,0,0,0,0]),(11, #[20,0,0,0,0,0,0]),(5, #[21,0,0,22,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[23,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s18_18_yes : check 4 aDomains s18_18 16 0 [2128,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_14_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_18_yes
private def s18_19 : Plan := #[(14, #[0,2,0,0,19,0,0]),(12, #[3,0,10,0,0,0,0]),(11, #[0,0,0,0,4,0,0]),(0, #[0,0,5,0,0,7,0]),(4, #[0,0,0,6,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(1, #[9,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[11,0,0,0,13,0,0]),(1, #[12,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(0, #[14,0,0,0,0,16,0]),(4, #[0,0,0,15,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[17,0,0,0,0,0,0]),(4, #[0,0,0,18,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,20,0,0,0,0,0]),(11, #[21,0,0,0,0,0,0]),(1, #[22,0,0,0,0,23,0]),(8, #[0,0,0,0,0,0,0]),(6, #[24,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s18_19_yes : check 4 aDomains s18_19 16 0 [8272,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_14_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8272,4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_19_yes
private theorem s18_8_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_14_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_14_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,1089,2305,8450,10248,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_14_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private theorem s18_1_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_8_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,2305,8450,10248,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,2305,8450,10248,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,2305,8450,10248,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,2305,8450,10248,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,2305,8450,10248,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,2305,8450,10248,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_8_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_8_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,2305,8450,10248,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,2305,8450,10248,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s18_20 : Plan := #[(13, #[0,2,0,0,12,0,0]),(14, #[0,0,0,0,3,0,0]),(11, #[4,0,0,0,0,0,0]),(7, #[0,0,0,0,0,5,0]),(1, #[6,0,0,0,0,10,0]),(2, #[0,0,0,0,0,7,0]),(8, #[0,8,0,0,0,0,0]),(12, #[0,0,0,9,0,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[11,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,13,0,0,0,0,0]),(11, #[14,0,0,0,0,0,0]),(7, #[0,0,0,0,0,15,0]),(1, #[16,0,0,0,0,18,0]),(2, #[0,0,0,0,0,17,0]),(5, #[0,0,0,0,0,0,0]),(2, #[19,0,0,0,0,0,0]),(12, #[0,0,0,20,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s18_20_yes : check 4 aDomains s18_20 16 0 [8257,2305,8450,10248,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s18_1_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s18_20_yes
theorem excluded18 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8450,10248,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8450,10248,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,10248,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8450,10248,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,10248,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_1_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8450,10248,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,10248,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8450,10248,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,10248,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s18_1_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
#print axioms excluded18
end ShanDenseSearch.FanoMRV
