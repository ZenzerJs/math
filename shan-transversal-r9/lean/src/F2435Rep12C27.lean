import F2435Rep12C26
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p115 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,7,13]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(16, #[0,0,0,5,0,0,0]),(6, #[0,0,0,0,6,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,12,0]),(4, #[0,0,9,0,0,0,0]),(3, #[10,0,0,0,0,0,0]),(16, #[0,0,11,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
def p116 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,9,13]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(15, #[5,0,7,0,0,0,0]),(4, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,0,0]),(3, #[11,0,0,0,0,0,0]),(2, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(2, #[15,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,9,14]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,7,0]),(3, #[0,0,0,0,0,6,0]),(15, #[0,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,12,0]),(3, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
theorem s12_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s12_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s12_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p119 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,3,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,4,8,0]),(3, #[0,5,0,0,0,7,0]),(5, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,9,0,0,11,0,0]),(5, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q119 : FanoMRV.check 4 (block ps) p119 18 0 [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q119
def p120 : FanoMRV.Plan := #[(4, #[0,2,10,0,0,0,0]),(12, #[3,0,6,7,0,0,0]),(13, #[0,0,4,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(13, #[0,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[11,0,13,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep12
