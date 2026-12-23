import F2435Rep16C20
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · exact s16_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8449,268,4106,2306,1544,7,56,73,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [err] at ha
  · exact s16_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p102 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,4]),(4, #[0,0,0,0,0,3,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q102 : FanoMRV.check 4 (block ps) p102 18 0 [8464,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q102
def p103 : FanoMRV.Plan := #[(15, #[0,0,0,2,0,0,4]),(4, #[0,0,0,0,3,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [8480,268,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
theorem s16_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s16_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,4106,2306,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p104 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [2060,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep16
