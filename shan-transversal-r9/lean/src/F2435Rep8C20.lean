import F2435Rep8C19
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p88 : FanoMRV.Plan := #[(2, #[0,2,4,6,15,0,0]),(13, #[0,0,0,0,3,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,7,0,0]),(15, #[0,0,0,0,0,8,0]),(9, #[9,11,0,0,0,0,13]),(4, #[0,10,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,12,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,14,0]),(5, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
def p89 : FanoMRV.Plan := #[(2, #[0,2,6,10,17,0,0]),(13, #[0,0,0,0,3,4,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,8,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,11,14,0]),(15, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,18,19,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,20,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
theorem s8_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s8_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · exact s8_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p90 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
end ShanDenseSearch.Fano2435.Rep8
