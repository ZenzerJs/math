import F2435Rep10C29
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p124 : FanoMRV.Plan := #[(3, #[2,0,0,0,8,12,0]),(14, #[0,0,3,0,0,5,0]),(5, #[0,0,4,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[6,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,9,0,0,10,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,13,0,0,14,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q124 : FanoMRV.check 4 (block ps) p124 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_124 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q124
def p125 : FanoMRV.Plan := #[(3, #[2,0,0,0,13,17,0]),(14, #[0,0,3,0,0,8,0]),(2, #[0,0,0,0,4,6,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,9,11,0]),(9, #[0,0,0,0,10,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,14,0,0,15,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,18,0,0,19,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,20,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q125 : FanoMRV.check 4 (block ps) p125 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_125 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q125
def p126 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,8,13]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(3, #[0,0,0,5,7,0,0]),(4, #[0,0,0,0,0,6,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[9,0,0,0,0,11,0]),(4, #[10,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[12,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q126 : FanoMRV.check 4 (block ps) p126 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q126
theorem s10_122 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s10_123 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s10_124 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_125 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p128 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,9,0]),(3, #[0,0,0,0,3,6,0]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[7,0,0,0,0,0,0]),(5, #[0,0,0,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,10,12,0]),(16, #[0,0,11,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(15, #[0,0,13,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q128 : FanoMRV.check 4 (block ps) p128 18 0 [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_128 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q128
def p130 : FanoMRV.Plan := #[(14, #[2,0,6,0,0,0,0]),(12, #[0,0,3,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[7,0,0,9,0,0,0]),(13, #[0,0,0,8,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep10
