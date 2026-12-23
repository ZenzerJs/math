import F2435Rep11C3
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · exact s11_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s11_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p22 : FanoMRV.Plan := #[(10, #[2,0,0,0,0,0,9]),(14, #[0,0,0,3,0,0,7]),(15, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[8,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,0,0,10,0,0,0]),(5, #[11,0,0,0,0,12,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [140,1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q22
def p23 : FanoMRV.Plan := #[(10, #[2,0,0,0,0,0,7]),(14, #[0,0,0,3,0,0,0]),(15, #[0,0,0,0,4,5,0]),(6, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,6,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[8,0,0,11,0,0,0]),(4, #[0,0,0,0,9,10,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,13,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [8204,1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
end ShanDenseSearch.Fano2435.Rep11
