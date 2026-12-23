import F2435Rep15C17
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p85 : FanoMRV.Plan := #[(15, #[0,0,2,6,0,0,11]),(8, #[0,0,0,3,0,0,5]),(12, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(8, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,12,13,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,14,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [8736,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8736,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
theorem s15_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_79 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 8712 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 8712 = false := by decide +kernel
    simp [err] at ha
  · exact s15_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
def p89 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,13]),(14, #[3,0,0,0,7,0,11]),(8, #[0,0,4,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,6,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,8,0,0,0,0]),(8, #[0,0,9,0,0,0,10]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(5, #[0,0,0,12,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[14,0,0,0,17,0,0]),(8, #[0,0,15,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,18,0,0,0,0]),(8, #[0,0,19,20,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [8449,268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
def p90 : FanoMRV.Plan := #[(9, #[0,0,0,2,0,0,4]),(16, #[0,0,0,0,0,0,3]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [8464,268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
def p91 : FanoMRV.Plan := #[(8, #[0,0,0,2,0,0,4]),(15, #[0,0,0,0,0,0,3]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q91 : FanoMRV.check 4 (block ps) p91 18 0 [8480,268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q91
end ShanDenseSearch.Fano2435.Rep15
