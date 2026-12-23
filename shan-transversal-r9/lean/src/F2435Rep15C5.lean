import F2435Rep15C4
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 8705 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 8705 = false := by decide +kernel
    simp [err] at ha
  · exact s15_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
def p25 : FanoMRV.Plan := #[(12, #[0,0,0,2,0,0,4]),(14, #[0,0,0,0,0,0,3]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8450,289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
def p26 : FanoMRV.Plan := #[(8, #[0,0,0,2,0,0,4]),(10, #[0,0,0,0,0,0,3]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [8452,289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
def p27 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,13]),(16, #[3,0,0,0,7,0,11]),(8, #[0,0,4,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,6,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,8,0]),(8, #[0,0,9,0,0,0,10]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(7, #[0,0,0,12,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[14,0,0,0,17,0,0]),(8, #[0,0,15,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,18,0]),(8, #[0,0,19,20,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [8456,289,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
theorem s15_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · exact s15_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,145,2320,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep15
