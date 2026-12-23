import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s16_4 : Plan := #[(14, #[0,0,0,2,0,0,10]),(5, #[0,0,0,0,3,7,0]),(9, #[0,0,0,0,0,4,0]),(0, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,0,6,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,8,0,0]),(2, #[0,0,0,0,0,9,0]),(7, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,11,14,0]),(11, #[0,0,0,0,0,12,0]),(8, #[0,0,0,13,0,0,0]),(5, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,15,0,0]),(4, #[0,0,0,16,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s16_4_yes : check 4 aDomains s16_4 16 0 [200,336,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_3_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,336,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_4_yes
private def s16_5 : Plan := #[(0, #[0,0,0,2,0,4,0]),(6, #[0,3,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,5,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s16_5_yes : check 4 aDomains s16_5 16 0 [584,336,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_3_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,336,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_5_yes
private def s16_6 : Plan := #[(0, #[0,0,2,0,0,6,0]),(14, #[3,0,0,0,0,0,5]),(5, #[0,0,0,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,0,11]),(5, #[0,0,0,0,8,9,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,10,0,0]),(7, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,12,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s16_6_yes : check 4 aDomains s16_6 16 0 [1096,336,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_3_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1096,336,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_6_yes
private theorem s16_2_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_3_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_3_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_3_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 4168 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 4168 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [336,145,2305,8456,9232,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s16_8 : Plan := #[(0, #[0,0,2,4,0,15,0]),(6, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[0,5,10,0,0,12,0]),(9, #[0,0,6,0,0,8,0]),(7, #[0,0,0,0,0,0,7]),(14, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,9,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(11, #[0,0,0,0,0,0,0]),(10, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,14,0,0]),(3, #[0,0,0,0,0,0,0]),(6, #[16,19,0,0,0,0,0]),(10, #[0,17,0,0,0,0,0]),(11, #[0,0,0,0,0,0,18]),(4, #[0,0,0,0,0,0,0]),(10, #[20,0,0,0,0,0,0]),(8, #[0,0,0,0,21,0,0]),(7, #[0,0,0,0,0,0,0])]
private theorem s16_8_yes : check 4 aDomains s16_8 16 0 [200,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_7_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_8_yes
private def s16_9 : Plan := #[(0, #[0,0,0,2,0,3,0]),(6, #[0,0,0,0,0,0,0]),(6, #[0,4,6,0,0,0,0]),(10, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_9_yes : check 4 aDomains s16_9 16 0 [584,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_7_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_9_yes
private def s16_10 : Plan := #[(0, #[0,0,2,0,0,6,0]),(5, #[0,3,0,0,0,4,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,5,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,7,0,0,0,12,0]),(9, #[0,0,0,0,0,8,0]),(3, #[0,0,0,0,0,0,9]),(2, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,13,0,0,0,0,0]),(3, #[0,0,0,0,0,0,14]),(2, #[0,0,0,15,0,0,0]),(10, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s16_10_yes : check 4 aDomains s16_10 16 0 [1096,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_7_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1096,2128,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_10_yes
private theorem s16_2_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_7_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_7_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_7_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 4168 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 4168 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2128,145,2305,8456,9232,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private theorem s16_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [145,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [145,2305,8456,9232,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,2305,8456,9232,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_2_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,2305,8456,9232,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,2305,8456,9232,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,2305,8456,9232,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,2305,8456,9232,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_2_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,2305,8456,9232,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,2305,8456,9232,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,2305,8456,9232,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,2305,8456,9232,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private def s16_12 : Plan := #[(13, #[0,2,0,0,10,0,0]),(0, #[0,0,0,3,0,8,0]),(14, #[0,0,0,4,0,0,6]),(4, #[0,0,0,0,0,5,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,7,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,9]),(11, #[0,0,0,0,0,0,0]),(0, #[0,0,0,11,0,19,0]),(7, #[0,12,0,0,0,0,15]),(11, #[0,0,0,0,0,0,13]),(10, #[14,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(11, #[0,16,0,0,0,0,0]),(3, #[0,0,0,0,0,17,0]),(10, #[0,0,0,18,0,0,0]),(14, #[0,0,0,0,0,0,0]),(7, #[0,20,0,0,0,0,22]),(11, #[0,0,0,0,0,0,21]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s16_12_yes : check 4 aDomains s16_12 16 0 [200,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_11_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_12_yes
private def s16_15 : Plan := #[(14, #[0,2,0,3,0,0,9]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,4,6]),(2, #[0,0,0,0,0,0,5]),(5, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,7,0]),(7, #[0,8,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,10,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_15_yes : check 4 aDomains s16_15 16 0 [137,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_14_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_15_yes
private def s16_16 : Plan := #[(3, #[0,0,0,0,0,2,7]),(2, #[3,0,0,0,0,0,6]),(4, #[4,0,0,0,0,5,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[0,8,0,10,0,0,0]),(7, #[0,0,0,0,9,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,11,0,0,13,0,0]),(11, #[0,0,0,0,12,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_16_yes : check 4 aDomains s16_16 16 0 [1033,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_14_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1033,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_16_yes
private def s16_17 : Plan := #[(3, #[0,0,0,2,0,0,7]),(7, #[0,3,0,0,0,0,5]),(11, #[0,0,0,0,0,0,4]),(14, #[0,0,0,0,0,0,0]),(11, #[0,6,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(7, #[0,8,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s16_17_yes : check 4 aDomains s16_17 16 0 [4105,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_14_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_17_yes
private theorem s16_13_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_14_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 521 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 521 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_14_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_14_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [208,584,529,2305,8456,9232,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
private def s16_18 : Plan := #[(14, #[2,0,0,6,0,0,0]),(7, #[0,0,0,0,3,0,4]),(8, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0]),(0, #[7,0,0,12,0,16,0]),(2, #[0,0,0,0,0,8,11]),(3, #[0,0,0,0,0,0,9]),(7, #[10,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,0,15,0]),(8, #[0,0,0,0,0,14,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,17,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s16_18_yes : check 4 aDomains s16_18 16 0 [336,584,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_13_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_18_yes
private def s16_19 : Plan := #[(0, #[2,0,0,5,0,7,0]),(6, #[0,3,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,6,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,8,10,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s16_19_yes : check 4 aDomains s16_19 16 0 [2128,584,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_13_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_19_yes
private theorem s16_11_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_13_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_13_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_13_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [584,529,2305,8456,9232,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private def s16_21 : Plan := #[(3, #[0,0,0,0,0,2,9]),(2, #[0,0,0,3,0,0,6]),(4, #[0,0,4,0,0,5,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,7,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[10,11,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_21_yes : check 4 aDomains s16_21 16 0 [137,1096,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_20_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,1096,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_21_yes
private def s16_22 : Plan := #[(3, #[2,0,0,0,0,0,8]),(13, #[0,3,0,0,5,0,0]),(14, #[0,0,0,0,0,0,4]),(7, #[0,0,0,0,0,0,0]),(14, #[0,6,0,0,0,0,0]),(6, #[7,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[9,12,0,0,0,0,0]),(2, #[0,0,0,10,0,0,0]),(7, #[0,11,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[13,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s16_22_yes : check 4 aDomains s16_22 16 0 [4105,1096,529,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_20_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,1096,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_22_yes
private theorem s16_11_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_20_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 521 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 521 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 1033 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 1033 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_20_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,529,2305,8456,9232,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
private theorem s16_1_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [529,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_11_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [529,2305,8456,9232,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [529,2305,8456,9232,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_11_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_11_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [529,2305,8456,9232,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [529,2305,8456,9232,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [529,2305,8456,9232,7,56,896,3200,12416,5376] 4168 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [529,2305,8456,9232,7,56,896,3200,12416,5376] 4168 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [529,2305,8456,9232,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [529,2305,8456,9232,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s16_25 : Plan := #[(0, #[0,0,2,9,0,0,0]),(14, #[0,0,0,3,0,0,6]),(3, #[0,0,0,0,0,0,4]),(5, #[5,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,7,0,0,0]),(5, #[0,0,8,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,10,0,0,12]),(4, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,13,0,0,0,0]),(4, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_25_yes : check 4 aDomains s16_25 16 0 [336,200,4113,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_24_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [336,200,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_25_yes
private def s16_26 : Plan := #[(0, #[0,0,2,4,0,0,0]),(6, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,5,0,0,0,11]),(2, #[6,0,0,0,0,0,9]),(4, #[0,0,0,0,7,8,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,12,0,14,0,0,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,15,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_26_yes : check 4 aDomains s16_26 16 0 [2128,200,4113,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_24_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2128,200,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_26_yes
private theorem s16_23_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_24_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_24_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [200,4113,2305,8456,9232,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private def s16_27 : Plan := #[(6, #[0,0,0,0,2,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s16_27_yes : check 4 aDomains s16_27 16 0 [584,4113,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_23_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_27_yes
private def s16_29 : Plan := #[(3, #[0,0,2,0,0,0,13]),(2, #[0,0,0,3,0,0,6]),(6, #[4,5,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[7,9,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[10,12,0,0,0,0,0]),(9, #[0,11,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[14,16,0,0,0,0,0]),(4, #[0,0,0,0,15,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,17,19,0,0,0]),(5, #[18,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[20,0,0,0,23,0,0]),(4, #[0,0,0,0,21,22,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,24,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s16_29_yes : check 4 aDomains s16_29 16 0 [137,1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_28_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_29_yes
private def s16_30 : Plan := #[(3, #[2,0,0,0,0,0,8]),(13, #[0,3,0,0,5,0,0]),(14, #[0,0,0,0,0,0,4]),(5, #[0,0,0,0,0,0,0]),(14, #[0,6,0,0,0,0,0]),(6, #[0,0,0,0,0,7,0]),(10, #[0,0,0,0,0,0,0]),(14, #[9,15,0,0,0,0,0]),(2, #[0,0,0,10,0,0,0]),(13, #[0,11,0,0,13,0,0]),(5, #[12,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,14,0]),(10, #[0,0,0,0,0,0,0]),(2, #[16,0,0,21,0,0,0]),(13, #[17,0,0,0,19,0,0]),(5, #[0,18,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,20,0]),(10, #[0,0,0,0,0,0,0]),(13, #[22,0,0,0,24,0,0]),(5, #[0,23,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,25,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s16_30_yes : check 4 aDomains s16_30 16 0 [521,1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s16_28_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [521,1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s16_30_yes
private theorem s16_23_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_28_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_28_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 1033 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 1033 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 4105 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 4105 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1096,4113,2305,8456,9232,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
private theorem s16_1_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4113,2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_23_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4113,2305,8456,9232,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,2305,8456,9232,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_23_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_23_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4113,2305,8456,9232,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,2305,8456,9232,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4113,2305,8456,9232,7,56,896,3200,12416,5376] 4168 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,2305,8456,9232,7,56,896,3200,12416,5376] 4168 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4113,2305,8456,9232,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,2305,8456,9232,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
theorem excluded16 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8456,9232,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8456,9232,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9232,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_1_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8456,9232,7,56,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9232,7,56,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8456,9232,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9232,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · exact s16_1_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8456,9232,7,56,896,3200,12416,5376] 8209 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9232,7,56,896,3200,12416,5376] 8209 = false := by decide +kernel
    simp [hn] at hy
#print axioms excluded16
end ShanDenseSearch.FanoMRV
