import F2435Rep13C25
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
def p118 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(16, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q118 : FanoMRV.check 4 (block ps) p118 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q118
theorem s13_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s13_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p119 : FanoMRV.Plan := #[(3, #[2,10,0,0,14,16,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,0,4,7,0,0,0]),(4, #[0,0,0,0,5,6,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,9,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,11,12,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,13,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,17]),(13, #[0,0,0,0,0,0,0])]
theorem q119 : FanoMRV.check 4 (block ps) p119 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q119
theorem s13_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s13_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep13
