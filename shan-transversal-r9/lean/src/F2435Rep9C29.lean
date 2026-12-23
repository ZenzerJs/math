import F2435Rep9C28
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_128 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · exact s9_129 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · exact s9_130 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p131 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,0,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q131 : FanoMRV.check 4 (block ps) p131 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_131 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q131
def p132 : FanoMRV.Plan := #[(4, #[2,0,0,0,0,5,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q132 : FanoMRV.check 4 (block ps) p132 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_132 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q132
theorem s9_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_127 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_128 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s9_131 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_132 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p134 : FanoMRV.Plan := #[(4, #[2,8,0,0,11,15,0]),(14, #[3,0,0,6,0,0,0]),(8, #[0,4,0,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[7,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,9,0,0,0,0,0]),(8, #[0,0,0,0,10,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[12,0,0,14,0,0,0]),(8, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[16,0,0,18,0,0,0]),(9, #[0,0,0,0,0,17,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep9
