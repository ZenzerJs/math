import F2435Rep17C10
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s17_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8736,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
theorem s17_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8705 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8705 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8706 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8706 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8708 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8708 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8712 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8712 = false := by decide +kernel
    simp [err] at ha
  · exact s17_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
theorem s17_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s17_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s17_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p54 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,12,0]),(4, #[0,3,0,0,0,6,0]),(13, #[0,0,0,4,0,0,0]),(16, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[7,0,0,9,0,0,0]),(8, #[0,0,0,8,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,10]),(8, #[0,0,0,11,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,13,0,0,16,0,0]),(12, #[0,0,0,14,0,0,0]),(15, #[15,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[17,0,0,19,0,0,0]),(9, #[0,0,0,18,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,20]),(9, #[0,0,0,21,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [580,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
end ShanDenseSearch.Fano2435.Rep17
