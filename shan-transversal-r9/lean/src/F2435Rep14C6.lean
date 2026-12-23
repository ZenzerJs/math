import F2435Rep14C5
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p26 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,14]),(15, #[3,0,0,0,7,12,0]),(16, #[0,0,0,0,4,6,0]),(3, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[8,0,0,0,0,10,0]),(3, #[0,0,9,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,11,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,15,16,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1034,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
def p27 : FanoMRV.Plan := #[(11, #[2,0,0,13,0,0,0]),(15, #[3,0,0,0,6,11,0]),(13, #[0,0,0,4,0,0,0]),(3, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,9,0]),(3, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,14,15,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
theorem s14_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · exact s14_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s14_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p28 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,11,0]),(3, #[0,3,7,0,0,0,0]),(8, #[4,0,0,0,6,0,0]),(13, #[0,0,0,5,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,8,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(3, #[0,12,15,0,0,0,0]),(8, #[0,13,0,0,14,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,16,0,18,0,0,0]),(12, #[0,0,0,0,17,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,19,0,0,0,0,0]),(14, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [4624,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
def p29 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,11,0]),(3, #[0,3,7,0,0,0,0]),(9, #[4,0,0,0,6,0,0]),(12, #[0,0,0,5,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,8,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(3, #[0,12,15,0,0,0,0]),(9, #[0,13,0,0,14,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,16,0,18,0,0,0]),(13, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,19,0,0,0,0,0]),(14, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [4640,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep14
