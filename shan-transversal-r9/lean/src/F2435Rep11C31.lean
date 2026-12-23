import F2435Rep11C30
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p133 : FanoMRV.Plan := #[(3, #[2,0,7,0,8,14,0]),(10, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[9,0,0,12,0,0,0]),(12, #[10,0,0,0,0,0,0]),(16, #[0,0,0,11,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[13,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[15,0,0,18,0,0,0]),(13, #[16,0,0,0,0,0,0]),(15, #[0,0,0,17,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[19,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q133 : FanoMRV.check 4 (block ps) p133 18 0 [4108,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_133 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q133
theorem s11_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_130 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_131 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s11_132 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_133 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 8204 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 8204 = false := by decide +kernel
    simp [err] at ha
theorem s11_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s11_124 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_129 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p136 : FanoMRV.Plan := #[(3, #[2,0,0,0,10,14,0]),(14, #[0,0,0,3,0,0,9]),(10, #[4,0,0,0,7,0,8]),(2, #[0,0,0,0,5,6,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q136 : FanoMRV.check 4 (block ps) p136 18 0 [266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q136
end ShanDenseSearch.Fano2435.Rep11
