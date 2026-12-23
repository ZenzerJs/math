import F2435Rep11C5
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · exact s11_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 8204 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 8204 = false := by decide +kernel
    simp [err] at ha
theorem s11_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · exact s11_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s11_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p28 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,9]),(11, #[0,0,0,0,0,0,3]),(10, #[0,0,4,0,0,6,0]),(5, #[0,0,0,0,0,0,5]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,7,8,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(11, #[0,0,0,10,0,0,0]),(15, #[11,0,0,0,14,15,0]),(16, #[0,0,0,0,12,13,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [138,8450,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,8450,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
def p29 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,10]),(11, #[3,0,0,0,0,0,5]),(15, #[4,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,6,8,0]),(16, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,9,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[11,0,0,0,0,0,0]),(15, #[12,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep11
