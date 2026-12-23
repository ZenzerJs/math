import F2435Rep9C27
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_125 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q125
theorem s9_121 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s9_122 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s9_123 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_124 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_125 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p127 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,9,0]),(3, #[0,0,0,0,3,6,0]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[7,0,0,0,0,0,0]),(5, #[0,0,0,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,10,0,0,0]),(3, #[0,0,0,0,11,12,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q127 : FanoMRV.check 4 (block ps) p127 18 0 [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
def p129 : FanoMRV.Plan := #[(12, #[2,0,0,4,0,0,0]),(13, #[0,0,0,3,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q129 : FanoMRV.check 4 (block ps) p129 18 0 [8450,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q129
def p130 : FanoMRV.Plan := #[(7, #[2,0,0,0,14,0,0]),(3, #[3,0,0,0,12,13,0]),(14, #[4,0,6,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,7,0,0,9,0,0]),(12, #[0,0,0,8,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[10,0,0,11,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[15,0,0,0,21,22,0]),(14, #[16,0,19,0,0,0,0]),(10, #[0,17,0,0,0,0,0]),(8, #[18,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,20,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q130 : FanoMRV.check 4 (block ps) p130 18 0 [8456,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_130 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q130
end ShanDenseSearch.Fano2435.Rep9
