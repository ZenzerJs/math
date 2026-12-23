import F2435Rep9C25
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [140,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(4, #[2,0,0,0,4,10,0]),(2, #[3,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[5,0,0,8,0,0,0]),(2, #[6,0,0,0,7,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(12, #[0,0,0,0,0,0,0]),(8, #[11,0,0,14,0,0,0]),(2, #[12,0,0,0,0,13,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [268,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
def p118 : FanoMRV.Plan := #[(3, #[2,0,0,0,11,14,0]),(10, #[3,0,5,0,0,7,0]),(4, #[4,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,0,6,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[8,9,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,12,0,0,13,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,16,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q118 : FanoMRV.check 4 (block ps) p118 18 0 [2060,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q118
def p119 : FanoMRV.Plan := #[(3, #[2,0,0,0,12,15,0]),(10, #[3,0,6,0,0,7,0]),(4, #[4,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,8,10,0]),(4, #[0,0,0,0,9,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,13,0,0,14,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,16,0,0,17,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q119 : FanoMRV.check 4 (block ps) p119 18 0 [4108,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q119
theorem s9_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s9_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,2306,1544,7,56,73,896,3200,12416,5376] 8204 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,2306,1544,7,56,73,896,3200,12416,5376] 8204 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep9
