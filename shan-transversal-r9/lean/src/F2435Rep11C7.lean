import F2435Rep11C6
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [1034,8450,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1034,8450,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
theorem s11_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · exact s11_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [err] at ha
def p31 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,9]),(7, #[0,0,0,0,0,0,3]),(14, #[0,0,4,0,0,6,0]),(5, #[0,0,0,0,0,0,5]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,7,8,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,10,0,0,0]),(15, #[11,0,0,0,14,15,0]),(16, #[0,0,0,0,12,13,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [140,8452,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,8452,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
def p32 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,10]),(7, #[3,0,0,0,0,0,5]),(15, #[4,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,6,8,0]),(16, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,9,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[11,0,0,0,0,0,0]),(15, #[12,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [1036,8452,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1036,8452,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
end ShanDenseSearch.Fano2435.Rep11
