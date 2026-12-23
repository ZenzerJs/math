import F2435Rep18C27
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s18_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s18_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p114 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [2576,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
theorem s18_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
theorem s18_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_79 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep18
