import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s4_4 : Plan := #[(0, #[0,0,2,11,0,18,0]),(2, #[0,0,0,0,0,3,8]),(3, #[0,0,0,0,0,0,4]),(5, #[0,0,0,0,0,5,7]),(9, #[0,0,0,0,0,0,6]),(7, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,9,0]),(6, #[0,10,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,15,0]),(8, #[0,0,0,0,0,13,0]),(9, #[0,0,0,0,14,0,0]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,16,0,0]),(5, #[0,0,0,0,17,0,0]),(7, #[0,0,0,0,0,0,0]),(2, #[0,0,19,0,0,0,22]),(3, #[0,0,0,0,0,0,20]),(5, #[0,21,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,23,0,0,0,0]),(5, #[0,24,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s4_4_yes : check 4 aDomains s4_4 16 0 [200,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_3_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_4_yes
private def s4_5 : Plan := #[(13, #[0,0,0,0,0,0,2]),(3, #[0,0,0,0,0,3,0]),(0, #[0,0,0,4,0,0,0]),(6, #[0,5,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s4_5_yes : check 4 aDomains s4_5 16 0 [584,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_3_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_5_yes
private def s4_6 : Plan := #[(0, #[0,0,2,6,0,0,0]),(3, #[0,0,0,0,0,0,3]),(2, #[0,0,0,0,0,4,0]),(7, #[0,5,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,0,7,0,0,0,14]),(4, #[8,0,0,0,11,0,0]),(8, #[0,0,0,0,9,0,0]),(9, #[0,10,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[12,0,0,0,0,0,0]),(9, #[0,0,0,0,13,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[15,0,0,0,16,0,0]),(10, #[0,0,0,0,0,0,0]),(8, #[17,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s4_6_yes : check 4 aDomains s4_6 16 0 [4168,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_3_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4168,145,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_6_yes
private theorem s4_2_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_3_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_3_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 1096 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 1096 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_3_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [145,1120,1552,2305,8456,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s4_8 : Plan := #[(0, #[0,0,2,6,0,0,0]),(3, #[0,0,0,0,0,0,3]),(2, #[4,0,0,0,0,0,0]),(7, #[0,5,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,7,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s4_8_yes : check 4 aDomains s4_8 16 0 [200,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_7_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [200,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_8_yes
private def s4_9 : Plan := #[(0, #[2,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,3]),(4, #[0,0,0,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(3, #[6,0,0,0,0,0,9]),(13, #[0,0,0,0,0,0,7]),(6, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(4, #[11,0,0,0,0,13,0]),(8, #[0,0,0,0,0,12,0]),(5, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s4_9_yes : check 4 aDomains s4_9 16 0 [584,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_7_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [584,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_9_yes
private def s4_10 : Plan := #[(4, #[2,0,0,7,0,0,0]),(8, #[0,0,0,3,0,0,0]),(0, #[0,0,4,0,0,0,0]),(7, #[0,5,0,0,0,0,0]),(5, #[0,0,0,0,0,0,6]),(10, #[0,0,0,0,0,0,0]),(8, #[8,0,0,0,0,0,0]),(0, #[0,0,9,0,0,0,0]),(11, #[0,10,0,0,0,0,0]),(5, #[11,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,12]),(6, #[0,0,0,0,0,0,0])]
private theorem s4_10_yes : check 4 aDomains s4_10 16 0 [4168,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_7_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4168,4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_10_yes
private theorem s4_2_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 12 [200,328,584,1096,2120,4168,8264] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_7_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 328 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 328 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_7_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 1096 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 1096 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 2120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 2120 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_7_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 8264 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4113,1120,1552,2305,8456,7,56,896,3200,12416,5376] 8264 = false := by decide +kernel
    simp [hn] at hy
private def s4_11 : Plan := #[(4, #[2,0,0,5,0,0,0]),(8, #[0,0,0,3,0,0,0]),(12, #[0,0,0,0,0,4,0]),(10, #[0,0,0,0,0,0,0]),(8, #[6,0,0,0,0,0,0]),(12, #[0,0,0,0,0,7,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s4_11_yes : check 4 aDomains s4_11 16 0 [8209,1120,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_2_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8209,1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_11_yes
private theorem s4_1_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1120,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_2_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1120,1552,2305,8456,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1120,1552,2305,8456,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1120,1552,2305,8456,7,56,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1120,1552,2305,8456,7,56,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1120,1552,2305,8456,7,56,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1120,1552,2305,8456,7,56,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1120,1552,2305,8456,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1120,1552,2305,8456,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_2_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s4_2_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s4_13 : Plan := #[(4, #[0,0,0,2,0,0,0]),(8, #[0,0,0,0,0,0,0])]
private theorem s4_13_yes : check 4 aDomains s4_13 16 0 [145,8288,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_12_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [145,8288,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_13_yes
private def s4_14 : Plan := #[(4, #[0,0,0,0,0,0,0])]
private theorem s4_14_yes : check 4 aDomains s4_14 16 0 [4113,8288,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_12_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4113,8288,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_14_yes
private def s4_15 : Plan := #[(13, #[2,8,0,0,15,0,0]),(4, #[0,0,3,4,6,0,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,5,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[9,0,0,12,0,0,0]),(7, #[0,0,0,0,10,11,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,13,0,14,0,0]),(11, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,16,17,22,0,0]),(11, #[0,0,0,0,0,0,0]),(9, #[0,18,0,0,0,0,0]),(11, #[19,0,0,0,0,0,0]),(0, #[20,0,0,0,0,0,0]),(10, #[0,0,0,21,0,0,0]),(2, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
private theorem s4_15_yes : check 4 aDomains s4_15 16 0 [8209,8288,1552,2305,8456,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s4_12_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8209,8288,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s4_15_yes
private theorem s4_1_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8288,1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 1 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_12_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8288,1552,2305,8456,7,56,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8288,1552,2305,8456,7,56,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8288,1552,2305,8456,7,56,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8288,1552,2305,8456,7,56,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8288,1552,2305,8456,7,56,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8288,1552,2305,8456,7,56,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8288,1552,2305,8456,7,56,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8288,1552,2305,8456,7,56,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_12_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s4_12_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem excluded4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1552,2305,8456,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 14 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [1552,2305,8456,7,56,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1552,2305,8456,7,56,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1552,2305,8456,7,56,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1552,2305,8456,7,56,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1552,2305,8456,7,56,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1552,2305,8456,7,56,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_1_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1552,2305,8456,7,56,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1552,2305,8456,7,56,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1552,2305,8456,7,56,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1552,2305,8456,7,56,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [hn] at hy
  · exact s4_1_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
#print axioms excluded4
end ShanDenseSearch.FanoMRV
