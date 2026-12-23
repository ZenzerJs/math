import F2435Rep19C11
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [8720,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8720,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p57 : FanoMRV.Plan := #[(2, #[0,0,2,0,8,0,0]),(16, #[3,0,0,6,0,0,0]),(11, #[4,0,0,0,0,0,0]),(12, #[0,0,0,5,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,7,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(16, #[9,0,0,11,0,0,0]),(8, #[0,0,0,10,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,12]),(4, #[0,13,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [8736,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8736,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
theorem s19_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [8705,8706,8708,8712,8720,8736,8768] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8705 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8705 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8706 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8706 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8708 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8708 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8712 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8712 = false := by decide +kernel
    simp [err] at ha
  · exact s19_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8768 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] 8768 = false := by decide +kernel
    simp [err] at ha
theorem s19_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4162,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4162,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s19_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4162,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s19_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4162,2561,1544,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1544,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4162,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep19
