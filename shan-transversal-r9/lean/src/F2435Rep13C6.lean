import F2435Rep13C5
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p27 : FanoMRV.Plan := #[(15, #[2,0,0,0,6,11,0]),(16, #[0,0,0,0,3,5,0]),(3, #[0,0,4,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(3, #[0,0,8,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [140,1034,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,1034,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
def p28 : FanoMRV.Plan := #[(15, #[2,0,0,0,6,9,0]),(9, #[3,0,0,0,0,0,0]),(3, #[0,4,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,8]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,10,0]),(12, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [8204,1034,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,1034,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
theorem s13_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] 4108 = false := by decide +kernel
    simp [err] at ha
  · exact s13_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p29 : FanoMRV.Plan := #[(11, #[2,0,0,13,0,0,0]),(15, #[3,0,0,0,6,11,0]),(13, #[0,0,0,4,0,0,0]),(4, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(3, #[0,0,8,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(15, #[14,0,0,0,18,21,0]),(13, #[15,0,0,0,0,0,0]),(3, #[0,0,16,0,0,0,0]),(4, #[17,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,20]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,22,0]),(8, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
end ShanDenseSearch.Fano2435.Rep13
