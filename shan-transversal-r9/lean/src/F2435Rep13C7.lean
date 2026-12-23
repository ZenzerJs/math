import F2435Rep13C6
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · exact s13_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s13_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p30 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,14,0]),(3, #[0,3,7,0,0,11,0]),(12, #[0,0,0,4,0,0,6]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,8,0,0,10]),(9, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,12]),(8, #[0,0,0,13,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,15,16,0,0,17,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [4624,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,14,0]),(3, #[0,3,7,0,11,0,0]),(12, #[0,0,4,5,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,8,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,12]),(9, #[0,0,0,13,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,15,16,0,17,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [4640,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
theorem s13_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s13_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p34 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,12]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,6,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[7,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,11,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,13]),(2, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep13
