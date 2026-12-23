import F2435Rep9C26
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s9_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p122 : FanoMRV.Plan := #[(4, #[2,0,0,0,10,14,0]),(14, #[0,0,0,3,0,0,9]),(10, #[4,0,0,0,7,0,8]),(3, #[0,0,0,5,0,0,0]),(12, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q122 : FanoMRV.check 4 (block ps) p122 18 0 [266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_122 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q122
def p123 : FanoMRV.Plan := #[(3, #[2,0,0,0,11,15,0]),(14, #[0,0,3,0,0,5,0]),(5, #[0,0,4,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[6,8,0,0,0,0,0]),(4, #[0,0,0,7,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,9,10,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,13,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,14,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,16,0,0,17,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,18,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q123 : FanoMRV.check 4 (block ps) p123 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_123 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q123
def p124 : FanoMRV.Plan := #[(3, #[2,0,0,0,10,14,0]),(14, #[0,0,3,0,0,5,0]),(4, #[0,0,0,4,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,6,8,0]),(4, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,9,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,11,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,13,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,15,0,0,16,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,17,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q124 : FanoMRV.check 4 (block ps) p124 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_124 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q124
def p125 : FanoMRV.Plan := #[(4, #[2,0,0,0,10,14,0]),(14, #[0,0,0,3,0,0,9]),(3, #[0,0,0,4,0,0,0]),(10, #[5,7,0,0,8,0,0]),(12, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q125 : FanoMRV.check 4 (block ps) p125 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep9
