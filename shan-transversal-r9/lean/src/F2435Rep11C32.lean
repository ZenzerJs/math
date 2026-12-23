import F2435Rep11C31
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p137 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,7,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,4,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0])]
theorem q137 : FanoMRV.check 4 (block ps) p137 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_137 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q137
def p138 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,6,9]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(4, #[0,0,0,8,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(2, #[11,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q138 : FanoMRV.check 4 (block ps) p138 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_138 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q138
def p139 : FanoMRV.Plan := #[(3, #[2,0,0,0,7,12,0]),(4, #[0,0,0,0,3,5,0]),(13, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,11,0]),(14, #[0,0,0,0,0,0,9]),(13, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,16,0,0]),(14, #[0,0,0,0,0,0,14]),(12, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q139 : FanoMRV.check 4 (block ps) p139 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_139 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q139
theorem s11_135 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s11_136 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s11_137 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_138 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_139 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p141 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,11,0]),(5, #[3,0,0,0,7,0,0]),(6, #[0,0,0,0,4,0,0]),(9, #[5,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(9, #[0,0,0,0,0,9,0]),(8, #[10,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,12,0,0,0]),(7, #[13,0,0,0,15,0,0]),(15, #[14,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,16,18,0]),(6, #[0,0,0,0,17,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q141 : FanoMRV.check 4 (block ps) p141 18 0 [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_141 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q141
end ShanDenseSearch.Fano2435.Rep11
