import F2435Rep14C4
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · exact s14_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,2312,1537,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,2312,1537,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · exact s14_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p24 : FanoMRV.Plan := #[(15, #[2,0,0,0,6,11,0]),(16, #[0,0,0,0,3,5,0]),(3, #[0,4,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(3, #[0,8,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,10,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [1036,138,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1036,138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
def p25 : FanoMRV.Plan := #[(15, #[2,0,0,0,5,10,0]),(9, #[0,0,0,3,0,0,0]),(3, #[0,0,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[6,0,0,0,0,8,0]),(3, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,9,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,11,0]),(12, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8204,138,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
theorem s14_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s14_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s14_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep14
