import F2435Rep4C16
namespace ShanDenseSearch.Fano2435.Rep4
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s4_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2312,1544,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2312,1544,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
theorem s4_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s4_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep4
