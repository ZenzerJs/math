import F2435Rep2C21
namespace ShanDenseSearch.Fano2435.Rep2
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s2_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s2_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p104 : FanoMRV.Plan := #[(2, #[0,2,4,6,11,0,0]),(13, #[0,0,0,0,3,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,7,0,0]),(15, #[0,0,0,0,0,8,0]),(3, #[0,9,10,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(2, #[0,2,6,10,17,0,0]),(13, #[0,0,0,0,3,4,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,8,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,11,14,0]),(15, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,18,19,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,20,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s2_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
theorem s2_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s2_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s2_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s2_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p106 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep2
