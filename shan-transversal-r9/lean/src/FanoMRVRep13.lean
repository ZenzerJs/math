import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s13_4 : Plan := #[(4, #[0,0,2,0,9,14,0]),(9, #[3,0,0,0,0,0,6]),(10, #[0,0,0,0,0,0,4]),(14, #[0,5,0,0,0,0,0]),(1, #[0,0,0,0,0,0,0]),(10, #[7,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(1, #[0,0,10,0,0,11,13]),(10, #[0,0,0,0,0,0,0]),(11, #[0,12,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(1, #[0,0,15,0,0,16,20]),(11, #[0,0,0,0,0,0,0]),(2, #[0,0,17,0,0,0,18]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,19]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,21]),(14, #[0,0,0,0,0,0,0])]
private theorem s13_4_yes : check 4 aDomains s13_4 16 0 [194,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_3_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_4_yes
private def s13_5 : Plan := #[(4, #[0,0,2,0,0,4,0]),(9, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(1, #[0,0,5,0,0,0,6]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_5_yes : check 4 aDomains s13_5 16 0 [2114,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_3_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_5_yes
private def s13_6 : Plan := #[(4, #[0,0,2,0,10,0,0]),(12, #[0,3,0,0,7,0,0]),(9, #[0,0,0,0,0,4,5]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,8,9]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_6_yes : check 4 aDomains s13_6 16 0 [4162,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_3_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,1089,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_6_yes
private theorem s13_2_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_3_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_3_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_3_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s13_8 : Plan := #[(11, #[0,2,0,0,6,0,0]),(13, #[0,0,3,4,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(1, #[0,0,7,10,0,0,0]),(2, #[0,0,0,8,0,0,0]),(6, #[0,0,0,0,9,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,11,0,0,0,0]),(5, #[0,0,0,0,12,0,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s13_8_yes : check 4 aDomains s13_8 16 0 [194,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_7_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_8_yes
private def s13_9 : Plan := #[(4, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_9_yes : check 4 aDomains s13_9 16 0 [2114,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_7_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_9_yes
private def s13_10 : Plan := #[(4, #[0,0,2,0,4,0,0]),(9, #[0,0,0,0,0,0,3]),(10, #[0,0,0,0,0,0,0]),(11, #[5,0,0,0,11,0,0]),(12, #[0,6,9,0,0,0,0]),(9, #[0,7,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(1, #[0,0,0,10,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,12,15,0,0,0,0]),(9, #[0,13,0,0,0,0,14]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[16,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s13_10_yes : check 4 aDomains s13_10 16 0 [4162,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_7_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,8257,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_10_yes
private theorem s13_2_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_7_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_7_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_7_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,137,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private theorem s13_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [137,2305,8450,9224,7,56,896,3200,12416,5376] 193 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,2305,8450,9224,7,56,896,3200,12416,5376] 193 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,2305,8450,9224,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,2305,8450,9224,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,2305,8450,9224,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,2305,8450,9224,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_2_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [137,2305,8450,9224,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,2305,8450,9224,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,2305,8450,9224,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,2305,8450,9224,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_2_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s13_12 : Plan := #[(7, #[0,0,0,0,2,15,0]),(4, #[3,0,0,0,0,11,0]),(11, #[0,4,0,0,0,0,7]),(12, #[0,0,0,0,0,5,0]),(5, #[0,0,6,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(1, #[0,0,0,8,0,0,10]),(2, #[0,0,0,0,0,0,9]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,12,0,0,0,0,0]),(11, #[0,0,0,0,0,0,13]),(1, #[0,0,0,0,0,0,14]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,16,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_12_yes : check 4 aDomains s13_12 16 0 [193,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_11_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_12_yes
private def s13_15 : Plan := #[(12, #[0,2,0,0,0,5,0]),(9, #[3,0,0,4,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[6,0,0,7,0,0,0]),(6, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
private theorem s13_15_yes : check 4 aDomains s13_15 16 0 [2058,194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_14_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_15_yes
private def s13_16 : Plan := #[(12, #[0,2,0,0,8,0,0]),(11, #[0,0,0,0,3,0,6]),(8, #[4,0,0,0,0,0,0]),(1, #[5,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,7,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,12]),(8, #[10,0,0,0,0,0,0]),(5, #[0,0,11,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(8, #[13,17,0,0,0,0,0]),(13, #[0,14,16,0,0,0,0]),(14, #[0,0,15,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[0,0,0,18,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s13_16_yes : check 4 aDomains s13_16 16 0 [4106,194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_14_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4106,194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_16_yes
private theorem s13_13_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_14_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_14_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private def s13_17 : Plan := #[(4, #[2,0,0,0,0,6,0]),(1, #[3,0,0,0,0,0,5]),(2, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_17_yes : check 4 aDomains s13_17 16 0 [2114,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_13_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_17_yes
private def s13_18 : Plan := #[(9, #[0,0,0,2,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_18_yes : check 4 aDomains s13_18 16 0 [4162,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_13_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_18_yes
private theorem s13_11_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_13_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_13_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_13_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,521,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s13_19 : Plan := #[(7, #[2,0,0,0,7,10,0]),(4, #[0,0,0,0,3,5,0]),(9, #[0,4,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,9,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_19_yes : check 4 aDomains s13_19 16 0 [8257,521,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_11_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_19_yes
private theorem s13_1_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [521,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_11_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [521,2305,8450,9224,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [521,2305,8450,9224,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [521,2305,8450,9224,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [521,2305,8450,9224,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_11_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [521,2305,8450,9224,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [521,2305,8450,9224,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [521,2305,8450,9224,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [521,2305,8450,9224,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_11_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s13_22 : Plan := #[(4, #[2,0,9,0,0,0,0]),(11, #[0,3,0,0,0,0,7]),(12, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(5, #[0,0,0,0,0,6,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,8,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,10,0,0,0,0,0]),(11, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0])]
private theorem s13_22_yes : check 4 aDomains s13_22 16 0 [2114,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_21_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_22_yes
private def s13_24 : Plan := #[(11, #[0,2,0,0,8,0,10]),(12, #[0,0,3,0,6,0,0]),(8, #[0,0,0,0,4,0,0]),(5, #[0,0,0,0,5,0,0]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(1, #[0,0,0,9,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
private theorem s13_24_yes : check 4 aDomains s13_24 16 0 [138,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_23_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [138,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_24_yes
private def s13_25 : Plan := #[(12, #[0,2,0,0,4,0,0]),(13, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(13, #[0,5,0,0,0,0,7]),(14, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_25_yes : check 4 aDomains s13_25 16 0 [522,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_23_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [522,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_25_yes
private def s13_26 : Plan := #[(12, #[0,2,9,0,0,0,0]),(11, #[0,0,0,0,3,0,7]),(13, #[0,0,0,4,0,0,6]),(14, #[0,0,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,8,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,10,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_26_yes : check 4 aDomains s13_26 16 0 [2058,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_23_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_26_yes
private theorem s13_21_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_23_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_23_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_23_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private theorem s13_20_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_21_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_21_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s13_28 : Plan := #[(4, #[0,0,2,0,9,0,0]),(13, #[0,3,0,0,0,0,6]),(14, #[0,0,0,0,0,0,4]),(12, #[0,0,0,0,5,0,0]),(11, #[0,0,0,0,0,0,0]),(14, #[0,7,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,10,0,0,0,0,12]),(14, #[0,0,0,0,0,0,11]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_28_yes : check 4 aDomains s13_28 16 0 [194,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_27_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_28_yes
private def s13_29 : Plan := #[(4, #[2,0,7,0,0,0,0]),(11, #[3,0,0,0,0,0,5]),(5, #[0,0,0,4,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,6,0]),(6, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_29_yes : check 4 aDomains s13_29 16 0 [2114,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_27_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_29_yes
private def s13_30 : Plan := #[(4, #[2,0,11,0,15,0,0]),(1, #[3,0,8,0,0,0,10]),(2, #[0,0,4,0,0,0,7]),(13, #[0,5,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[0,0,0,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,12,13]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,14,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,16,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_30_yes : check 4 aDomains s13_30 16 0 [4162,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_27_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_30_yes
private theorem s13_20_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_27_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_27_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_27_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s13_32 : Plan := #[(4, #[0,0,2,0,4,0,0]),(13, #[0,3,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(11, #[0,5,0,0,7,0,0]),(13, #[0,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,0]),(5, #[0,0,8,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s13_32_yes : check 4 aDomains s13_32 16 0 [194,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_31_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_32_yes
private def s13_33 : Plan := #[(4, #[2,0,8,0,0,0,0]),(11, #[3,5,0,0,0,0,0]),(9, #[0,4,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,6,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s13_33_yes : check 4 aDomains s13_33 16 0 [2114,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_31_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_33_yes
private def s13_35 : Plan := #[(13, #[0,2,0,9,0,0,0]),(14, #[0,0,0,3,0,0,0]),(12, #[0,0,4,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[6,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,0]),(5, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,10,0,0,0,0,0]),(4, #[11,0,0,0,13,0,0]),(5, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_35_yes : check 4 aDomains s13_35 16 0 [196,4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_34_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [196,4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_35_yes
private def s13_36 : Plan := #[(4, #[2,0,9,0,11,0,0]),(1, #[3,0,0,6,0,0,0]),(2, #[0,0,0,4,0,0,0]),(6, #[0,0,0,0,5,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[7,0,0,0,0,0,0]),(6, #[0,0,0,0,8,0,0]),(5, #[0,0,0,0,0,0,0]),(1, #[0,0,10,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[12,0,14,0,0,0,0]),(6, #[0,0,13,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s13_36_yes : check 4 aDomains s13_36 16 0 [2116,4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s13_34_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2116,4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s13_36_yes
private theorem s13_31_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 11 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_34_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_34_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [hn] at hy
private theorem s13_20_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_31_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_31_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_31_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8257,4105,2305,8450,9224,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private theorem s13_1_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_20_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,2305,8450,9224,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,2305,8450,9224,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,2305,8450,9224,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,2305,8450,9224,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_20_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,2305,8450,9224,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,2305,8450,9224,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,2305,8450,9224,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,2305,8450,9224,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_20_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem excluded13 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8450,9224,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8450,9224,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,9224,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_1_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8450,9224,7,56,896,3200,12416,5376] 1033 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,9224,7,56,896,3200,12416,5376] 1033 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8450,9224,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,9224,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s13_1_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8450,9224,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8450,9224,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
#print axioms excluded13
end ShanDenseSearch.FanoMRV
