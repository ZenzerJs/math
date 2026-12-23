import F2435Rep13C24
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
def p112 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,6,10]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(4, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(2, #[12,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
def p113 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,4,0,0,5,0,0]),(2, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
theorem s13_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 138 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 138 = false := by decide +kernel
    simp [err] at ha
  · exact s13_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s13_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p115 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,11,0]),(5, #[3,0,0,0,7,0,0]),(6, #[0,0,0,0,4,0,0]),(9, #[5,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(9, #[0,0,0,0,0,9,0]),(8, #[10,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[12,0,15,20,0,0,0]),(3, #[0,0,0,0,13,14,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,16,18,0]),(6, #[0,0,0,0,17,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,21,0,0,0]),(15, #[0,0,0,0,0,0,22]),(16, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
def p116 : FanoMRV.Plan := #[(12, #[2,0,5,6,0,0,0]),(13, #[0,0,3,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(13, #[0,0,8,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(15, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep13
