import F2435Rep11C33
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_147 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q147
def p148 : FanoMRV.Plan := #[(4, #[2,0,0,0,3,4,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q148 : FanoMRV.check 4 (block ps) p148 18 0 [2058,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q148
def p149 : FanoMRV.Plan := #[(3, #[2,7,0,0,8,14,0]),(14, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[9,0,0,12,0,0,0]),(8, #[10,0,0,0,0,0,0]),(16, #[0,0,0,11,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[13,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[15,0,0,18,0,0,0]),(9, #[16,0,0,0,0,0,0]),(15, #[0,0,0,17,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[19,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [4106,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
theorem s11_145 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_146 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s11_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_149 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [err] at ha
theorem s11_134 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s11_140 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_145 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep11
