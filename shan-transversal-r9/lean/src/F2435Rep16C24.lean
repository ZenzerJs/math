import F2435Rep16C23
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
def p115 : FanoMRV.Plan := #[(2, #[2,0,0,0,7,12,0]),(4, #[0,0,0,0,3,5,0]),(13, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,11,0]),(14, #[0,0,0,0,0,0,9]),(13, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,16,0,0]),(14, #[0,0,0,0,0,0,14]),(12, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
theorem s16_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s16_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s16_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p117 : FanoMRV.Plan := #[(12, #[2,0,7,8,0,0,9]),(9, #[0,3,0,0,0,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(4, #[0,0,0,6,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(15, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [138,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
def p120 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,0,5]),(8, #[3,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
theorem q120 : FanoMRV.check 4 (block ps) p120 18 0 [196,8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [196,8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q120
def p121 : FanoMRV.Plan := #[(10, #[2,0,0,0,5,0,8]),(15, #[0,0,0,0,0,3,4]),(13, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,6,0,0,0,7]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0])]
theorem q121 : FanoMRV.check 4 (block ps) p121 18 0 [1092,8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_121 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1092,8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q121
def p122 : FanoMRV.Plan := #[(10, #[2,0,0,0,7,0,0]),(15, #[0,0,0,3,0,5,0]),(16, #[0,0,0,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,8,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q122 : FanoMRV.check 4 (block ps) p122 18 0 [8260,8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep16
