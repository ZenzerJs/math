import F2435Rep15C25
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_120 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · exact s15_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,266,4108,2308,1544,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · exact s15_122 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p123 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,8]),(12, #[3,0,0,5,0,0,0]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q123 : FanoMRV.check 4 (block ps) p123 18 0 [8464,266,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_123 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q123
def p124 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,6]),(12, #[3,0,0,0,0,0,5]),(13, #[0,0,0,4,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q124 : FanoMRV.check 4 (block ps) p124 18 0 [8480,266,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_124 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q124
theorem s15_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s15_123 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_124 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,4108,2308,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p125 : FanoMRV.Plan := #[(12, #[2,0,5,6,0,0,10]),(3, #[0,0,3,0,4,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(16, #[0,0,0,8,0,0,0]),(6, #[0,0,0,0,9,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(16, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep15
