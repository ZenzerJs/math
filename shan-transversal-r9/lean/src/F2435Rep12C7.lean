import F2435Rep12C6
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · exact s12_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s12_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p30 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,18]),(15, #[3,0,0,0,8,13,0]),(16, #[0,0,0,0,4,6,0]),(4, #[0,0,5,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,7,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[9,0,0,0,0,11,0]),(4, #[0,0,10,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,12,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[14,0,0,0,16,0,0]),(4, #[0,0,15,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,17,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,19,20,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(11, #[2,0,0,13,0,0,0]),(15, #[3,0,0,0,6,11,0]),(13, #[0,0,0,4,0,0,0]),(4, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(3, #[0,0,8,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,15,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
end ShanDenseSearch.Fano2435.Rep12
