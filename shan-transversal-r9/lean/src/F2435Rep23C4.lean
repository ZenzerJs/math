import F2435Rep23C3
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p25 : FanoMRV.Plan := #[(16, #[0,0,2,0,12,0,0]),(2, #[3,8,0,0,10,0,0]),(14, #[0,0,0,0,0,0,4]),(10, #[0,0,0,5,0,0,0]),(4, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(2, #[13,16,0,0,0,0,0]),(3, #[0,14,0,0,0,0,0]),(14, #[0,0,0,0,0,0,15]),(11, #[0,0,0,0,0,0,0]),(3, #[17,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,18]),(12, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [4176,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
theorem s23_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s23_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s23_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p26 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [2576,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
def p27 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [2592,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
theorem s23_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s23_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · exact s23_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep23
