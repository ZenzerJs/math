import F2435Rep9C3
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
theorem s9_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · exact s9_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,4616,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s9_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p21 : FanoMRV.Plan := #[(7, #[2,0,0,13,0,0,0]),(14, #[0,0,0,3,0,0,12]),(11, #[0,0,0,0,0,0,4]),(10, #[0,0,5,0,0,7,0]),(5, #[0,0,0,0,0,0,6]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,10,0]),(15, #[9,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(14, #[0,0,0,14,0,0,17]),(11, #[15,0,0,0,0,0,16]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
def p22 : FanoMRV.Plan := #[(11, #[2,0,0,13,0,0,0]),(10, #[0,0,0,3,0,0,12]),(7, #[0,0,0,0,0,0,4]),(14, #[0,0,5,0,0,7,0]),(5, #[0,0,0,0,0,0,6]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,10,0]),(15, #[9,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,11,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,14,0,0,17]),(7, #[15,0,0,0,0,0,16]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [8452,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q22
end ShanDenseSearch.Fano2435.Rep9
