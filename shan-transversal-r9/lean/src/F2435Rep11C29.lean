import F2435Rep11C28
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p122 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,9]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(4, #[0,0,0,8,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(2, #[11,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q122 : FanoMRV.check 4 (block ps) p122 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_122 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q122
def p123 : FanoMRV.Plan := #[(3, #[2,0,0,0,7,12,0]),(4, #[0,0,0,0,3,5,0]),(9, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,11,0]),(10, #[0,0,0,0,0,0,9]),(9, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,16,0,0]),(10, #[0,0,0,0,0,0,14]),(8, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q123 : FanoMRV.check 4 (block ps) p123 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_123 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q123
theorem s11_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s11_120 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s11_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_122 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_123 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p125 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,11,0]),(5, #[3,0,0,0,7,0,0]),(6, #[0,0,0,0,4,0,0]),(13, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(12, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,12,0,0,0]),(11, #[13,0,0,0,15,0,0]),(15, #[14,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,16,18,0]),(6, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,19,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q125 : FanoMRV.check 4 (block ps) p125 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_125 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q125
def p126 : FanoMRV.Plan := #[(3, #[0,0,2,6,0,0,0]),(8, #[3,0,0,5,0,0,0]),(9, #[0,0,0,4,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(11, #[7,0,0,0,13,0,0]),(8, #[8,0,11,12,0,0,0]),(13, #[0,9,0,0,0,0,0]),(15, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[14,0,17,18,0,0,0]),(16, #[15,0,0,0,0,0,0]),(12, #[0,16,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,19,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q126 : FanoMRV.check 4 (block ps) p126 18 0 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q126
def p127 : FanoMRV.Plan := #[(3, #[2,0,0,0,5,0,0]),(13, #[0,0,0,0,3,4,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep11
