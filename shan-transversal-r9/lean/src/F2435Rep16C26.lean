import F2435Rep16C25
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p125 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,4,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q125 : FanoMRV.check 4 (block ps) p125 18 0 [2058,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_125 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q125
def p126 : FanoMRV.Plan := #[(2, #[2,0,0,0,7,11,0]),(4, #[0,0,0,0,3,5,0]),(13, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,10,0]),(16, #[0,0,0,0,0,0,9]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[12,0,0,0,14,0,0]),(15, #[0,0,0,0,0,0,13]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q126 : FanoMRV.check 4 (block ps) p126 18 0 [8202,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q126
theorem s16_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s16_125 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s16_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p127 : FanoMRV.Plan := #[(3, #[2,12,0,0,16,18,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,0,4,9,0,0,0]),(2, #[0,0,0,0,5,7,0]),(4, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,10,11,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(12, #[0,0,13,14,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,15,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,17]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,19]),(13, #[0,0,0,0,0,0,0])]
theorem q127 : FanoMRV.check 4 (block ps) p127 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
end ShanDenseSearch.Fano2435.Rep16
