import F2435Rep9C4
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,2312,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,2312,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p23 : FanoMRV.Plan := #[(4, #[2,0,0,0,21,0,0]),(16, #[0,0,0,0,3,13,0]),(5, #[4,0,0,0,7,0,0]),(6, #[0,0,0,0,0,5,0]),(7, #[0,0,0,0,0,6,0]),(11, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,10,0]),(10, #[9,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[14,0,0,0,18,0,0]),(6, #[0,0,0,0,15,0,0]),(3, #[0,16,17,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[19,0,0,0,0,0,0]),(10, #[20,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [4624,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
def p24 : FanoMRV.Plan := #[(4, #[2,0,0,0,0,21,0]),(15, #[0,0,0,0,3,13,0]),(6, #[4,0,0,0,7,0,0]),(5, #[0,0,0,0,0,5,0]),(7, #[0,0,0,0,0,6,0]),(11, #[0,0,0,0,0,0,0]),(5, #[8,0,0,0,0,10,0]),(10, #[9,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[14,0,0,0,18,0,0]),(5, #[0,0,0,0,15,0,0]),(3, #[0,16,17,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(5, #[19,0,0,0,0,0,0]),(10, #[20,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [4640,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
theorem s9_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s9_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep9
