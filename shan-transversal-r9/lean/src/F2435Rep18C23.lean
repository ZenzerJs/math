import F2435Rep18C22
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s18_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p96 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q96 : FanoMRV.check 4 (block ps) p96 18 0 [2592,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q96
theorem s18_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_90 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2576 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2576 = false := by decide +kernel
    simp [err] at ha
  · exact s18_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p100 : FanoMRV.Plan := #[(2, #[0,0,2,9,14,0,0]),(4, #[0,0,0,3,6,8,0]),(15, #[0,0,0,0,0,0,4]),(12, #[0,0,0,5,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[10,0,0,0,0,12,0]),(4, #[0,0,0,0,0,11,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,13,0]),(15, #[0,0,0,0,0,0,0]),(13, #[15,0,0,0,0,18,0]),(16, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,0,17,0]),(9, #[0,0,0,0,0,0,0]),(16, #[19,0,0,0,0,0,0]),(8, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q100 : FanoMRV.check 4 (block ps) p100 18 0 [2116,578,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_100 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q100
def p101 : FanoMRV.Plan := #[(2, #[0,0,0,2,11,0,0]),(15, #[3,0,0,7,0,0,0]),(16, #[0,0,0,0,4,0,0]),(4, #[0,0,0,0,5,0,0]),(3, #[0,6,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(16, #[0,0,0,0,9,0,0]),(3, #[0,10,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,14,0,0]),(16, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q101 : FanoMRV.check 4 (block ps) p101 18 0 [4164,578,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep18
