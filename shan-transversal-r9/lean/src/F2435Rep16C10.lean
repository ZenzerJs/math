import F2435Rep16C9
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · exact s16_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [273,161,2336,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p49 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(13, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,8,0,0,0,0,0]),(7, #[0,9,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [2065,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
def p50 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,6,10]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[7,0,0,0,0,0,0]),(3, #[0,0,0,8,0,0,0]),(4, #[9,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,11]),(3, #[0,0,0,12,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [4113,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(2, #[0,2,7,12,0,0,0]),(4, #[0,0,3,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,5]),(13, #[0,0,0,6,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,8,0,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,10]),(9, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,13,15,0,0,0,0]),(13, #[0,0,0,0,0,0,14]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [8209,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
end ShanDenseSearch.Fano2435.Rep16
