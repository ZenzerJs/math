import F2435Rep15C26
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q125 : FanoMRV.check 4 (block ps) p125 18 0 [2058,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_125 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q125
def p126 : FanoMRV.Plan := #[(2, #[2,0,0,0,16,19,0]),(14, #[3,0,0,6,0,0,13]),(10, #[0,4,0,0,5,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,7,10,0]),(9, #[0,8,0,0,0,0,0]),(3, #[0,0,0,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,11,0,0,0,0,0]),(3, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,14,15,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,0,17,0,0,18]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,20,0,0,21]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q126 : FanoMRV.check 4 (block ps) p126 18 0 [8202,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q126
theorem s15_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s15_125 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s15_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p127 : FanoMRV.Plan := #[(3, #[2,14,0,0,18,20,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,0,4,9,0,0,0]),(4, #[0,0,0,0,5,7,0]),(2, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,8,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,12,0]),(2, #[0,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,13,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,15,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,17,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,19]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,21]),(13, #[0,0,0,0,0,0,0])]
theorem q127 : FanoMRV.check 4 (block ps) p127 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
end ShanDenseSearch.Fano2435.Rep15
