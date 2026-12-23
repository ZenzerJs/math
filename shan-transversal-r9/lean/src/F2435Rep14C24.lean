import F2435Rep14C23
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p112 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,9]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(4, #[0,0,0,8,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(2, #[11,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
def p113 : FanoMRV.Plan := #[(4, #[2,0,0,0,10,12,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,5,0,0]),(2, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,6,8,0]),(13, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,9,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,13]),(15, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
theorem s14_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s14_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s14_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p115 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,3,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,4,8,0]),(5, #[0,5,0,0,7,0,0]),(6, #[0,0,0,6,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,9,0,10,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
def p116 : FanoMRV.Plan := #[(3, #[0,2,6,0,0,0,0]),(8, #[3,0,5,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[7,0,10,11,0,0,0]),(9, #[0,0,8,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,0,0,0]),(9, #[0,0,13,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(8, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
end ShanDenseSearch.Fano2435.Rep14
