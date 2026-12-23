import F2435Rep20C22
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s20_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s20_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p98 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q98 : FanoMRV.check 4 (block ps) p98 18 0 [2576,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q98
theorem s20_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s20_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_90 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
theorem s20_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s20_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep20
