import F2435Rep10C35
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_137 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s10_142 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
theorem s10_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_136 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p149 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,17]),(13, #[3,0,0,0,0,0,0]),(4, #[4,0,0,5,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[6,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(4, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,0,13,0,0,0]),(2, #[14,0,0,0,0,0,0]),(16, #[0,0,15,0,0,0,0]),(4, #[0,0,0,16,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,18]),(3, #[0,0,0,19,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
def p151 : FanoMRV.Plan := #[(12, #[2,0,0,0,8,0,0]),(14, #[0,0,0,0,3,5,0]),(9, #[4,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(4, #[0,0,7,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q151 : FanoMRV.check 4 (block ps) p151 18 0 [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_151 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q151
def p152 : FanoMRV.Plan := #[(8, #[2,0,0,0,8,0,0]),(10, #[0,0,0,0,3,5,0]),(13, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,6,0,0,0]),(4, #[0,7,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep10
