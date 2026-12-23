import F2435Rep15C21
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [2060,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(2, #[2,0,0,0,16,19,0]),(10, #[3,0,0,6,0,0,13]),(14, #[0,4,0,0,5,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,7,10,0]),(13, #[0,8,0,0,0,0,0]),(3, #[0,0,0,0,0,9,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,11,0,0,0,0,0]),(3, #[0,0,0,0,12,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,14,15,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,17,0,0,18]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,20,0,0,21]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [8204,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
theorem s15_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s15_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s15_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p106 : FanoMRV.Plan := #[(3, #[2,0,14,0,18,20,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,0,4,9,0,0,0]),(4, #[0,0,0,0,5,7,0]),(2, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,12,0]),(2, #[0,0,0,0,0,11,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,13,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,15,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,17,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,21]),(9, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
end ShanDenseSearch.Fano2435.Rep15
