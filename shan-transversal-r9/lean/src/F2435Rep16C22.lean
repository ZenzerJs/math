import F2435Rep16C21
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(2, #[2,0,0,0,7,11,0]),(4, #[0,0,0,0,3,5,0]),(9, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,10,0]),(16, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[12,0,0,0,14,0,0]),(15, #[0,0,0,0,0,0,13]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [8204,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
theorem s16_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s16_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s16_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p106 : FanoMRV.Plan := #[(3, #[2,0,12,0,16,18,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,0,4,9,0,0,0]),(2, #[0,0,0,0,5,7,0]),(4, #[0,0,0,0,0,6,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,10,11,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,13,14,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,15,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,19]),(9, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
theorem s16_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s16_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep16
