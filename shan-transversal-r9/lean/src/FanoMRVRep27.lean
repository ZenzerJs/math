import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s27_4 : Plan := #[(13, #[2,0,0,0,0,0,22]),(2, #[0,0,3,0,0,5,16]),(5, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,6,0,0,0,11]),(14, #[0,0,0,7,0,0,0]),(5, #[0,8,0,0,10,0,0]),(9, #[0,0,0,0,9,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,12,14,0,0,0]),(5, #[0,13,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,15,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,17,0,0,20,0]),(4, #[0,0,0,0,0,18,19]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,21]),(11, #[0,0,0,0,0,0,0]),(6, #[0,0,0,23,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_4_yes : check 4 aDomains s27_4 16 0 [2120,1041,137,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_3_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2120,1041,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_4_yes
private def s27_5 : Plan := #[(13, #[2,0,0,0,0,0,15]),(3, #[0,0,3,0,0,0,9]),(14, #[0,0,0,4,0,0,0]),(2, #[0,0,0,0,0,5,8]),(4, #[0,6,0,0,7,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(14, #[0,0,10,13,0,0,0]),(2, #[0,0,0,0,0,11,0]),(4, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,16,0,0,0,0]),(14, #[17,0,0,21,0,0,0]),(6, #[0,18,0,20,0,0,0]),(10, #[0,0,0,19,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,22,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_5_yes : check 4 aDomains s27_5 16 0 [4168,1041,137,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_3_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4168,1041,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_5_yes
private theorem s27_2_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 200 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 200 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 584 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 584 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 1096 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 1096 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_3_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s27_3_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,137,1544,2305,4624,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s27_8 : Plan := #[(6, #[0,2,0,0,4,0,0]),(10, #[0,0,0,0,3,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s27_8_yes : check 4 aDomains s27_8 16 0 [208,2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_7_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [208,2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_8_yes
private def s27_9 : Plan := #[(3, #[0,0,2,0,0,15,0]),(14, #[3,0,0,0,0,12,0]),(2, #[0,0,0,4,0,8,0]),(4, #[0,5,0,0,0,7,0]),(8, #[0,0,0,0,0,6,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,9,0,0,0,11,0]),(8, #[0,0,0,0,0,10,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,0,13,0,0,0]),(5, #[0,0,0,0,14,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[16,0,0,0,0,0,0]),(2, #[0,0,17,19,0,0,0]),(4, #[0,0,0,0,0,18,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,20,0,0,0,22,0]),(8, #[0,0,0,0,0,21,0]),(7, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s27_9_yes : check 4 aDomains s27_9 16 0 [1104,2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_7_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1104,2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_9_yes
private theorem s27_6_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_7_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_7_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [hn] at hy
private def s27_10 : Plan := #[(13, #[2,0,0,4,0,0,0]),(6, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,5,0,0,0,0]),(14, #[6,0,0,0,0,0,0]),(4, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s27_10_yes : check 4 aDomains s27_10 16 0 [4168,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_6_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4168,8209,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_10_yes
private theorem s27_2_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 200 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 200 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 584 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 584 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 1096 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 1096 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_6_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s27_6_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8209,137,1544,2305,4624,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private theorem s27_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [137,1544,2305,4624,7,56,896,3200,12416,5376] 145 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,4624,7,56,896,3200,12416,5376] 145 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,4624,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,4624,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,4624,7,56,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,4624,7,56,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_2_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [137,1544,2305,4624,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,4624,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,4624,7,56,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,4624,7,56,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_2_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s27_12 : Plan := #[(13, #[0,0,0,2,0,0,18]),(1, #[3,0,0,0,0,0,14]),(14, #[0,0,4,0,0,6,0]),(3, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,7,0,0,0,12]),(6, #[8,10,0,0,0,0,0]),(10, #[0,9,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[11,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(6, #[13,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,15,0,0,0,0]),(14, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s27_12_yes : check 4 aDomains s27_12 16 0 [200,4105,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_11_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_12_yes
private def s27_14 : Plan := #[(13, #[0,0,0,2,0,0,22]),(3, #[0,0,3,0,0,0,15]),(14, #[4,0,0,0,0,9,0]),(2, #[0,0,0,5,0,0,7]),(5, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,10,0,0,12]),(5, #[0,0,0,0,11,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,13,0,0,14,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[16,0,0,0,0,18,0]),(4, #[17,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[19,0,0,0,0,0,21]),(8, #[0,0,0,0,0,0,20]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s27_14_yes : check 4 aDomains s27_14 16 0 [145,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_13_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [145,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_14_yes
private def s27_15 : Plan := #[(13, #[2,0,0,0,0,0,18]),(3, #[0,0,3,0,0,0,14]),(2, #[4,0,0,0,0,0,10]),(14, #[0,0,0,5,0,7,0]),(6, #[0,0,0,0,6,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,0,0,8,9,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,0,11,0,12,0]),(4, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[15,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,16]),(7, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s27_15_yes : check 4 aDomains s27_15 16 0 [1041,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_13_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1041,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_15_yes
private def s27_16 : Plan := #[(13, #[2,0,0,11,0,0,0]),(3, #[0,0,3,7,0,0,0]),(6, #[0,4,0,0,6,0,0]),(10, #[0,0,0,0,5,0,0]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,8,0,0,10,0,0]),(10, #[0,0,0,0,9,0,0]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,12,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_16_yes : check 4 aDomains s27_16 16 0 [8209,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_13_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8209,2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_16_yes
private theorem s27_11_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_13_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_13_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2120,4105,1544,2305,4624,7,56,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_13_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private theorem s27_1_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_11_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,1544,2305,4624,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,4624,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,4624,7,56,896,3200,12416,5376] 584 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,4624,7,56,896,3200,12416,5376] 584 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,4624,7,56,896,3200,12416,5376] 1096 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,4624,7,56,896,3200,12416,5376] 1096 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_11_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,1544,2305,4624,7,56,896,3200,12416,5376] 4168 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,4624,7,56,896,3200,12416,5376] 4168 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,4624,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,4624,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s27_19 : Plan := #[(3, #[0,0,2,0,0,10,0]),(2, #[0,0,0,3,0,7,0]),(14, #[4,0,0,0,0,6,0]),(6, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,0,0]),(5, #[0,9,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[11,0,0,0,14,0,0]),(14, #[0,0,12,0,0,0,0]),(6, #[13,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[15,0,0,0,0,0,0]),(6, #[0,0,0,16,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_19_yes : check 4 aDomains s27_19 16 0 [1104,145,8201,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_18_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1104,145,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_19_yes
private def s27_20 : Plan := #[(12, #[2,0,0,0,6,9,0]),(7, #[0,0,0,0,3,5,0]),(11, #[0,0,0,0,0,4,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(7, #[7,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,10,14,0,0,0]),(7, #[11,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(11, #[13,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[15,0,0,0,0,0,0]),(7, #[0,0,0,0,16,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s27_20_yes : check 4 aDomains s27_20 16 0 [8272,145,8201,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_18_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8272,145,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_20_yes
private theorem s27_17_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_18_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,8201,1544,2305,4624,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_18_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s27_22 : Plan := #[(12, #[0,0,0,0,2,8,0]),(3, #[0,0,3,0,0,6,0]),(6, #[4,0,0,5,0,0,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,7]),(11, #[0,0,0,0,0,0,0]),(3, #[0,0,9,0,0,0,0]),(14, #[0,0,0,10,0,0,0]),(6, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_22_yes : check 4 aDomains s27_22 16 0 [208,1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_21_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [208,1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_22_yes
private def s27_23 : Plan := #[(12, #[2,0,0,0,9,12,0]),(3, #[0,0,3,0,0,7,0]),(7, #[0,0,0,0,4,6,0]),(11, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,8,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[10,0,0,0,0,11,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[13,0,15,0,0,0,0]),(7, #[0,0,0,0,14,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[16,0,0,0,17,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s27_23_yes : check 4 aDomains s27_23 16 0 [8272,1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s27_21_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8272,1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s27_23_yes
private theorem s27_17_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 13 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_21_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1041,8201,1544,2305,4624,7,56,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_21_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private theorem s27_1_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8201,1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_17_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8201,1544,2305,4624,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,4624,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,4624,7,56,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,4624,7,56,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_17_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8201,1544,2305,4624,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,4624,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,4624,7,56,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,4624,7,56,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,4624,7,56,896,3200,12416,5376] 8209 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,4624,7,56,896,3200,12416,5376] 8209 = false := by decide +kernel
    simp [hn] at hy
theorem excluded27 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1544,2305,4624,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s27_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1544,2305,4624,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,4624,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,4624,7,56,896,3200,12416,5376] 521 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,4624,7,56,896,3200,12416,5376] 521 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,4624,7,56,896,3200,12416,5376] 1033 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,4624,7,56,896,3200,12416,5376] 1033 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,4624,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,4624,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s27_1_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s27_1_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
#print axioms excluded27
end ShanDenseSearch.FanoMRV
