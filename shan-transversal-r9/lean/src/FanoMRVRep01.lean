import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s1_4 : Plan := #[(7, #[2,0,0,0,0,6,0]),(1, #[0,0,3,0,0,4,5]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,0,0,10]),(9, #[0,0,0,8,9,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,12,0,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
private theorem s1_4_yes : check 4 aDomains s1_4 16 0 [2058,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_3_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_4_yes
private def s1_6 : Plan := #[(1, #[0,0,2,0,0,4,6]),(8, #[0,3,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,5,0,0,0]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,7]),(10, #[8,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
private theorem s1_6_yes : check 4 aDomains s1_6 16 0 [194,4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_5_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_6_yes
private def s1_7 : Plan := #[(12, #[0,2,0,0,0,0,12]),(11, #[3,0,0,0,0,0,9]),(8, #[0,0,0,0,4,0,7]),(1, #[0,0,5,0,0,0,6]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,8]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,10,0,0]),(5, #[0,0,0,11,0,0,0]),(6, #[0,0,0,0,0,0,0]),(11, #[13,0,0,0,0,0,0]),(8, #[0,14,0,0,16,0,0]),(1, #[0,0,0,0,0,0,15]),(2, #[0,0,0,0,0,0,0]),(1, #[0,0,17,0,0,0,18]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s1_7_yes : check 4 aDomains s1_7 16 0 [2114,4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_5_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_7_yes
private theorem s1_3_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_5_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_5_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4106,1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private theorem s1_2_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_3_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_3_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,137,1544,2305,8450,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private def s1_8 : Plan := #[(4, #[0,0,0,0,2,18,0]),(7, #[3,0,0,0,0,12,0]),(12, #[0,4,0,0,0,7,0]),(11, #[0,0,0,0,5,0,0]),(9, #[0,6,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(11, #[0,8,0,0,10,0,0]),(9, #[0,0,0,0,9,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,11,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,13,0,0,0,0,0]),(11, #[14,0,0,0,16,0,0]),(1, #[0,0,0,15,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,17,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(7, #[19,0,0,0,21,0,0]),(9, #[20,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,22,0,0,0,0,0]),(11, #[23,0,0,0,0,0,0]),(9, #[0,0,0,0,0,24,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s1_8_yes : check 4 aDomains s1_8 16 0 [8257,137,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_2_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_8_yes
private theorem s1_1_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [137,1544,2305,8450,7,56,896,3200,12416,5376] 193 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,8450,7,56,896,3200,12416,5376] 193 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,8450,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,8450,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,8450,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,8450,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_2_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [137,1544,2305,8450,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,8450,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [137,1544,2305,8450,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [137,1544,2305,8450,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_2_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s1_11 : Plan := #[(12, #[0,2,0,0,0,0,10]),(8, #[0,0,0,0,3,0,7]),(11, #[4,0,0,0,0,0,6]),(9, #[0,0,0,0,0,5,0]),(10, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(11, #[8,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,9]),(2, #[0,0,0,0,0,0,0]),(3, #[11,0,0,14,0,0,0]),(11, #[0,12,0,0,0,0,0]),(9, #[13,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(11, #[15,0,0,0,0,0,0]),(13, #[0,0,0,0,0,16,0]),(14, #[0,0,0,0,0,0,0])]
private theorem s1_11_yes : check 4 aDomains s1_11 16 0 [2114,138,4105,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_10_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,138,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_11_yes
private def s1_12 : Plan := #[(3, #[2,0,0,6,0,0,10]),(13, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,9]),(14, #[0,0,0,0,0,0,8]),(5, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,11,0,0,18,0,0]),(13, #[12,0,0,15,0,0,0]),(14, #[0,0,0,13,0,0,0]),(11, #[0,0,0,0,14,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[16,0,0,0,0,0,0]),(6, #[0,0,0,17,0,0,0]),(11, #[0,0,0,0,0,0,0]),(11, #[19,0,0,0,0,0,0]),(13, #[0,0,0,20,0,0,0]),(14, #[0,0,0,0,0,0,0])]
private theorem s1_12_yes : check 4 aDomains s1_12 16 0 [4162,138,4105,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_10_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,138,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_12_yes
private theorem s1_9_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_10_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_10_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [138,4105,1544,2305,8450,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s1_14 : Plan := #[(3, #[0,0,0,2,0,0,8]),(12, #[0,3,0,0,0,0,6]),(13, #[0,0,0,0,0,4,5]),(2, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,7,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,9,0,0,0,0,0]),(11, #[0,0,0,0,10,0,0]),(9, #[0,11,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s1_14_yes : check 4 aDomains s1_14 16 0 [194,2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_13_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_14_yes
private def s1_15 : Plan := #[(3, #[2,0,0,9,0,0,12]),(12, #[0,3,0,0,0,0,7]),(13, #[0,0,0,4,0,0,6]),(14, #[0,0,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,8,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,11]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[13,15,0,0,0,0,0]),(13, #[0,0,0,14,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[16,0,0,18,0,0,0]),(14, #[0,0,0,17,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s1_15_yes : check 4 aDomains s1_15 16 0 [4162,2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_13_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_15_yes
private theorem s1_9_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_13_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_13_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2058,4105,1544,2305,8450,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private theorem s1_1_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_9_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,1544,2305,8450,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,8450,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,8450,7,56,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,8450,7,56,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,8450,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,8450,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_9_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4105,1544,2305,8450,7,56,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,8450,7,56,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4105,1544,2305,8450,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4105,1544,2305,8450,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private def s1_17 : Plan := #[(7, #[0,0,0,0,2,4,0]),(9, #[0,0,0,0,0,0,3]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s1_17_yes : check 4 aDomains s1_17 16 0 [193,8201,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_16_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_17_yes
private def s1_19 : Plan := #[(7, #[0,0,0,0,2,13,0]),(12, #[0,3,0,0,0,8,0]),(11, #[4,0,0,0,0,0,6]),(5, #[0,0,0,5,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(11, #[9,0,0,0,0,0,11]),(1, #[10,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,14,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s1_19_yes : check 4 aDomains s1_19 16 0 [138,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_18_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [138,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_19_yes
private def s1_20 : Plan := #[(7, #[2,0,0,0,0,9,0]),(12, #[0,3,0,0,0,6,0]),(9, #[4,0,0,5,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[7,0,0,8,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s1_20_yes : check 4 aDomains s1_20 16 0 [2058,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_18_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_20_yes
private def s1_21 : Plan := #[(7, #[2,0,0,0,24,0,0]),(12, #[0,3,0,0,14,0,0]),(8, #[4,0,0,0,10,0,0]),(11, #[0,0,0,0,5,0,7]),(1, #[0,0,6,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,8,0,9,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,11]),(1, #[12,0,0,0,0,13,0]),(14, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(8, #[15,21,0,0,0,0,0]),(11, #[0,16,0,0,0,0,18]),(9, #[0,0,0,17,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,19,0,20,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,22]),(5, #[0,0,0,23,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s1_21_yes : check 4 aDomains s1_21 16 0 [4106,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s1_18_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4106,1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s1_21_yes
private theorem s1_16_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_18_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_18_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_18_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8201,1544,2305,8450,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private theorem s1_1_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8201,1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_16_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8201,1544,2305,8450,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,8450,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,8450,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,8450,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_16_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8201,1544,2305,8450,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,8450,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,8450,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,8450,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8201,1544,2305,8450,7,56,896,3200,12416,5376] 8257 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8201,1544,2305,8450,7,56,896,3200,12416,5376] 8257 = false := by decide +kernel
    simp [hn] at hy
theorem excluded1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1544,2305,8450,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_1_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1544,2305,8450,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,8450,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,8450,7,56,896,3200,12416,5376] 521 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,8450,7,56,896,3200,12416,5376] 521 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,8450,7,56,896,3200,12416,5376] 1033 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,8450,7,56,896,3200,12416,5376] 1033 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1544,2305,8450,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1544,2305,8450,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s1_1_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_1_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
#print axioms excluded1
end ShanDenseSearch.FanoMRV
