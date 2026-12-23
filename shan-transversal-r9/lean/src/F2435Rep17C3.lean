import F2435Rep17C2
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s17_15 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8705 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8705 = false := by decide +kernel
    simp [err] at ha
  · exact s17_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8712 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8712 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8720 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8720 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8736 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8736 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2144,4176,2568,1537,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
theorem s17_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4176,2568,1537,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1537,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1537,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1537,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s17_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1537,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1537,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s17_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1537,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1537,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1537,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1537,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep17
