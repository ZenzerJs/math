import F2435Rep2C5
namespace ShanDenseSearch.Fano2435.Rep2
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [2562,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
def p29 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [2564,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,8,0]),(15, #[0,0,0,0,0,3,0]),(3, #[0,4,6,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,9,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [2568,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [2576,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
theorem s2_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s2_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2336,1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2336,1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p32 : FanoMRV.Plan := #[(2, #[0,2,4,6,13,0,0]),(13, #[0,0,3,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,7,0,0,0,0]),(15, #[0,0,0,0,0,8,0]),(3, #[0,9,11,0,0,0,0]),(12, #[0,0,0,0,10,0,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,12,0,0]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,14,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p33 : FanoMRV.Plan := #[(2, #[0,2,6,10,17,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,14,0]),(15, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,18,0,0,19,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,20,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep2
