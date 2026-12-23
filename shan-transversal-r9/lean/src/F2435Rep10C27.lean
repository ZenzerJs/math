import F2435Rep10C26
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p110 : FanoMRV.Plan := #[(3, #[2,0,0,0,13,17,0]),(10, #[0,0,3,0,0,8,0]),(2, #[0,0,0,0,4,6,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,9,11,0]),(13, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,12,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,14,0,0,15,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,18,0,0,19,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,20,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
def p111 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,8,13]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(3, #[0,0,0,5,7,0,0]),(4, #[0,0,0,0,0,6,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[9,0,0,0,0,11,0]),(4, #[10,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[12,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
theorem s10_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s10_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s10_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p113 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(3, #[0,0,0,0,3,6,0]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[7,0,0,0,0,0,0]),(5, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,10,12,0]),(16, #[0,0,11,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(15, #[0,0,13,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
def p115 : FanoMRV.Plan := #[(10, #[2,0,6,0,0,0,0]),(8, #[0,0,3,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[7,0,0,9,0,0,0]),(9, #[0,0,0,8,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [6145,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6145,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
def p116 : FanoMRV.Plan := #[(9, #[2,0,8,0,0,0,0]),(16, #[0,0,3,0,0,6,0]),(10, #[0,0,0,4,0,0,0]),(12, #[5,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [6160,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep10
