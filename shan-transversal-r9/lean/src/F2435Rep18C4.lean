import F2435Rep18C3
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_4 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s18_5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s18_8 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p20 : FanoMRV.Plan := #[(9, #[0,0,2,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [2576,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
def p21 : FanoMRV.Plan := #[(8, #[0,0,2,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [2592,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
theorem s18_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s18_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p25 : FanoMRV.Plan := #[(2, #[0,0,0,2,7,15,0]),(3, #[0,0,0,0,3,5,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,6,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,8,0,14,0]),(9, #[9,0,0,0,0,12,0]),(16, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(12, #[0,0,0,0,0,0,0]),(12, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,16,22,0,0]),(8, #[17,0,0,0,0,20,0]),(15, #[0,0,18,0,0,0,0]),(4, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[21,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [4164,2114,2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
end ShanDenseSearch.Fano2435.Rep18
