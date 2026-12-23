import F2435Rep9C24
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · exact s9_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p113 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,0,0]),(13, #[0,0,0,0,3,4,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
def p114 : FanoMRV.Plan := #[(4, #[2,0,0,0,0,5,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
theorem s9_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s9_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s9_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p116 : FanoMRV.Plan := #[(4, #[2,0,8,0,11,15,0]),(10, #[3,0,0,6,0,0,0]),(12, #[0,4,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[7,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[12,0,0,14,0,0,0]),(12, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[16,0,0,18,0,0,0]),(13, #[0,0,0,0,0,17,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep9
