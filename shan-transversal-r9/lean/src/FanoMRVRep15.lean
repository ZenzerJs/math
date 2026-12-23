import FanoMRV
namespace ShanDenseSearch.FanoMRV
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def s15_4 : Plan := #[(4, #[0,0,2,0,4,9,0]),(1, #[3,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,5,7,0,0,0,0]),(6, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,8,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(0, #[10,0,0,17,0,0,0]),(12, #[0,0,0,11,15,0,0]),(1, #[0,0,0,12,0,13,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,0,14,0,0,0]),(13, #[0,0,0,0,0,0,0]),(1, #[0,0,0,16,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,0,0]),(5, #[0,19,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s15_4_yes : check 4 aDomains s15_4 16 0 [577,194,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_3_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [577,194,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_4_yes
private def s15_5 : Plan := #[(13, #[0,0,0,0,2,0,9]),(14, #[0,0,0,0,0,0,3]),(0, #[4,0,7,0,0,0,0]),(2, #[0,0,5,0,0,0,0]),(5, #[0,6,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,10,0,0]),(0, #[11,0,14,0,0,0,0]),(1, #[0,0,12,0,0,0,0]),(6, #[0,13,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,15,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s15_5_yes : check 4 aDomains s15_5 16 0 [1089,194,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_3_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,194,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_5_yes
private def s15_6 : Plan := #[(13, #[0,0,0,2,8,0,0]),(14, #[0,0,0,0,3,0,0]),(4, #[0,0,0,0,4,5,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,6,0,0,0,0,0]),(12, #[0,0,7,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,9,0,0,0]),(4, #[0,0,0,0,10,11,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,12,0,0,0,0,0]),(12, #[0,0,13,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s15_6_yes : check 4 aDomains s15_6 16 0 [8257,194,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_3_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,194,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_6_yes
private theorem s15_2_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 193 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 193 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_3_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_3_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [194,324,2305,8456,9218,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_3_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s15_8 : Plan := #[(13, #[0,0,0,2,0,0,11]),(14, #[0,0,0,0,0,0,3]),(4, #[4,0,0,0,0,9,0]),(12, #[0,0,5,0,0,7,0]),(9, #[0,0,0,0,0,0,6]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(0, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[0,0,0,12,0,0,0]),(4, #[13,0,0,0,0,18,0]),(12, #[0,0,14,0,0,16,0]),(10, #[0,0,0,0,0,0,15]),(5, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,17]),(0, #[0,0,0,0,0,0,0]),(12, #[0,0,19,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s15_8_yes : check 4 aDomains s15_8 16 0 [193,2114,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_7_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,2114,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_8_yes
private def s15_9 : Plan := #[(13, #[2,0,0,9,0,0,0]),(14, #[0,0,0,3,0,0,0]),(4, #[4,0,0,0,0,6,0]),(9, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,7,0,0,0,0,0]),(12, #[0,0,8,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(14, #[10,0,0,0,0,0,0]),(4, #[11,0,0,0,0,13,0]),(10, #[0,0,0,12,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[0,14,0,0,0,0,0]),(12, #[0,0,15,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
private theorem s15_9_yes : check 4 aDomains s15_9 16 0 [8257,2114,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_7_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8257,2114,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_9_yes
private theorem s15_2_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_7_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 577 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 577 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 1089 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 1089 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2114,324,2305,8456,9218,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_7_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
private def s15_11 : Plan := #[(0, #[0,0,2,9,0,11,0]),(5, #[0,3,6,0,0,0,0]),(6, #[0,0,4,0,0,0,0]),(14, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,7,0,0,0,0,0]),(12, #[0,0,0,0,8,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,10,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,12,0,0,16,0,0]),(6, #[0,0,0,0,13,0,0]),(13, #[14,0,0,0,0,0,0]),(14, #[0,0,0,15,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,17,0,0,0,0,0]),(14, #[18,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0])]
private theorem s15_11_yes : check 4 aDomains s15_11 16 0 [138,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_10_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [138,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_11_yes
private def s15_12 : Plan := #[(1, #[2,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
private theorem s15_12_yes : check 4 aDomains s15_12 16 0 [522,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_10_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [522,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_12_yes
private def s15_13 : Plan := #[(1, #[2,0,0,0,0,7,10]),(2, #[0,0,0,0,0,3,4]),(13, #[0,0,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(3, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,9]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,11]),(3, #[0,0,0,0,0,0,0])]
private theorem s15_13_yes : check 4 aDomains s15_13 16 0 [2058,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_10_c4 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2058,4162,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_13_yes
private theorem s15_2_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 4 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_10_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_10_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_10_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [4162,324,2305,8456,9218,7,56,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [hn] at hy
private theorem s15_1_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [324,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_2_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [324,2305,8456,9218,7,56,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [324,2305,8456,9218,7,56,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [324,2305,8456,9218,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [324,2305,8456,9218,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [324,2305,8456,9218,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [324,2305,8456,9218,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_2_c4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_2_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [324,2305,8456,9218,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [324,2305,8456,9218,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private def s15_16 : Plan := #[(5, #[0,0,2,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s15_16_yes : check 4 aDomains s15_16 16 0 [521,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_15_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [521,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_16_yes
private def s15_17 : Plan := #[(7, #[0,2,0,0,9,18,0]),(13, #[0,0,0,3,6,0,0]),(14, #[0,0,0,0,4,0,0]),(6, #[5,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[0,0,0,7,0,0,0]),(6, #[8,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(13, #[0,10,0,14,0,0,0]),(14, #[0,0,0,11,0,0,0]),(5, #[12,0,0,0,0,0,0]),(10, #[13,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[0,15,0,0,0,0,0]),(6, #[16,0,0,0,0,0,0]),(9, #[17,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(1, #[0,0,0,0,0,19,22]),(2, #[0,0,0,0,0,0,20]),(12, #[0,0,21,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,23,0]),(12, #[0,0,24,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s15_17_yes : check 4 aDomains s15_17 16 0 [1033,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_15_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1033,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_17_yes
private def s15_18 : Plan := #[(13, #[0,2,0,10,0,0,0]),(14, #[0,0,0,3,0,0,0]),(5, #[4,0,0,0,0,7,0]),(6, #[0,0,0,0,0,5,0]),(4, #[0,0,0,0,6,0,0]),(7, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(7, #[0,0,0,0,9,0,0]),(4, #[0,0,0,0,0,0,0]),(14, #[0,11,0,0,0,0,0]),(5, #[12,0,0,0,0,15,0]),(6, #[0,0,0,0,0,13,0]),(4, #[0,0,0,0,14,0,0]),(7, #[0,0,0,0,0,0,0]),(6, #[16,0,0,0,0,0,0]),(7, #[0,0,0,0,17,0,0]),(4, #[0,0,0,0,0,0,0])]
private theorem s15_18_yes : check 4 aDomains s15_18 16 0 [4105,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_15_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,193,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_18_yes
private theorem s15_14_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 137 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 137 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_15_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_15_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_15_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [193,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
private def s15_20 : Plan := #[(5, #[2,5,0,0,0,0,0]),(6, #[0,3,0,0,0,0,0]),(8, #[0,0,4,0,0,0,0]),(1, #[0,0,0,0,0,0,0]),(6, #[6,0,0,0,0,0,0]),(8, #[0,0,7,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
private theorem s15_20_yes : check 4 aDomains s15_20 16 0 [137,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_19_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [137,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_20_yes
private def s15_21 : Plan := #[(1, #[2,0,0,0,0,10,15]),(2, #[0,0,0,0,0,3,4]),(5, #[0,0,0,0,0,0,0]),(5, #[0,5,9,0,0,0,0]),(6, #[6,0,0,0,0,0,0]),(8, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[11,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,12]),(4, #[0,0,0,0,0,13,0]),(12, #[14,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[16,0,0,0,0,21,0]),(5, #[17,19,0,0,0,0,0]),(4, #[0,0,0,0,0,18,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,0,20,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[22,0,0,0,0,0,0]),(4, #[0,0,0,0,0,23,0]),(12, #[24,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
private theorem s15_21_yes : check 4 aDomains s15_21 16 0 [1033,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_19_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1033,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_21_yes
private def s15_22 : Plan := #[(5, #[2,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
private theorem s15_22_yes : check 4 aDomains s15_22 16 0 [4105,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_19_c5 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [4105,577,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_22_yes
private theorem s15_14_c2 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 0 [137,265,521,1033,2057,4105,8201] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_19_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 265 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 265 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 521 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 521 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_19_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2057 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_19_c5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8201 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [577,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8201 = false := by decide +kernel
    simp [hn] at hy
private def s15_24 : Plan := #[(13, #[0,2,0,0,9,0,0]),(14, #[0,0,0,0,3,0,0]),(0, #[4,0,7,0,0,0,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,6,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,8,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,10,0,0,0,0,0]),(0, #[11,0,14,0,0,0,0]),(6, #[0,0,0,0,0,12,0]),(5, #[0,13,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,15,0]),(10, #[0,0,0,0,0,0,0])]
private theorem s15_24_yes : check 4 aDomains s15_24 16 0 [194,1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_23_c0 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [194,1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_24_yes
private def s15_25 : Plan := #[(13, #[2,0,0,0,9,0,0]),(14, #[0,0,0,0,3,0,0]),(0, #[4,0,6,0,0,0,0]),(5, #[0,0,0,0,0,5,0]),(8, #[0,0,0,0,0,0,0]),(1, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,8,0]),(6, #[0,0,0,0,0,0,0]),(14, #[10,0,0,0,0,0,0]),(0, #[11,0,13,0,0,0,0]),(6, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,15,0]),(5, #[0,0,0,0,0,0,0])]
private theorem s15_25_yes : check 4 aDomains s15_25 16 0 [322,1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] = true := by decide +kernel
private theorem s15_23_c1 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [322,1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := impossible h hits (by decide +kernel) sub s15_25_yes
private theorem s15_14_c3 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 7 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_23_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_23_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [1089,8260,2305,8456,9218,7,56,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [hn] at hy
private theorem s15_1_c6 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [8260,2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 3 [193,321,577,1089,2113,4161,8257] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_14_c0 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8260,2305,8456,9218,7,56,896,3200,12416,5376] 321 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8260,2305,8456,9218,7,56,896,3200,12416,5376] 321 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_14_c2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_14_c3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [8260,2305,8456,9218,7,56,896,3200,12416,5376] 2113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8260,2305,8456,9218,7,56,896,3200,12416,5376] 2113 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8260,2305,8456,9218,7,56,896,3200,12416,5376] 4161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8260,2305,8456,9218,7,56,896,3200,12416,5376] 4161 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [8260,2305,8456,9218,7,56,896,3200,12416,5376] 8257 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [8260,2305,8456,9218,7,56,896,3200,12416,5376] 8257 = false := by decide +kernel
    simp [hn] at hy
theorem excluded15 {H : List Nat} (h : Coherent 4 H) (hits : ∀ (d : Nat) opts, aDomains[d]? = some opts → ∃ t ∈ opts, t ∈ H) (sub : [2305,8456,9218,7,56,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨t,ht,hm⟩ := hits 11 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hy := h [2305,8456,9218,7,56,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9218,7,56,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_1_c1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have hy := h [2305,8456,9218,7,56,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9218,7,56,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8456,9218,7,56,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9218,7,56,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8456,9218,7,56,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9218,7,56,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [hn] at hy
  · have hy := h [2305,8456,9218,7,56,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have hn : admissible 4 [2305,8456,9218,7,56,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [hn] at hy
  · exact s15_1_c6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
#print axioms excluded15
end ShanDenseSearch.FanoMRV
