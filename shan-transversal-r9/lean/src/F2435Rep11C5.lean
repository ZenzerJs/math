import F2435Rep11C4
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s11_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p25 : FanoMRV.Plan := #[(10, #[2,0,0,8,0,0,0]),(14, #[0,0,0,3,0,0,5]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,6,7,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,9]),(4, #[0,0,0,0,10,11,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [140,8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
def p26 : FanoMRV.Plan := #[(10, #[2,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,3]),(15, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,0,10]),(4, #[0,0,0,0,8,9,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,11,12,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [1036,8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1036,8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
end ShanDenseSearch.Fano2435.Rep11
