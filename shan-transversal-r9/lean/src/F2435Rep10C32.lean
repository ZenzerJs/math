import F2435Rep10C31
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_128 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_129 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s10_133 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_134 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p135 : FanoMRV.Plan := #[(4, #[2,13,0,0,17,19,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,0,4,9,0,0,0]),(2, #[0,0,0,0,5,7,0]),(6, #[0,0,0,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,10,0,0,0]),(5, #[0,11,0,0,12,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,14,15,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,16,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,18]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,20]),(13, #[0,0,0,0,0,0,0])]
theorem q135 : FanoMRV.check 4 (block ps) p135 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_135 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q135
theorem s10_121 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_122 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · exact s10_127 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p139 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,13]),(4, #[3,6,8,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(2, #[0,5,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,7,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,9,0,0,11,0]),(9, #[0,0,10,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,12,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0])]
theorem q139 : FanoMRV.check 4 (block ps) p139 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_139 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q139
end ShanDenseSearch.Fano2435.Rep10
