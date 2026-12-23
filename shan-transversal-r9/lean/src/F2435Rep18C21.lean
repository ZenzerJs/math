import F2435Rep18C20
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p89 : FanoMRV.Plan := #[(2, #[0,0,2,9,0,19,0]),(8, #[3,0,0,0,8,0,0]),(15, #[0,4,0,0,0,0,6]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,7,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,11,14,0]),(16, #[0,0,12,0,0,0,0]),(4, #[0,13,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,15,17,0,0,0]),(4, #[0,16,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,18,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[20,0,0,0,0,0,0]),(8, #[0,0,0,0,21,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [2116,4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
theorem s18_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4162,2561,1552,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1552,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4162,2561,1552,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1552,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s18_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4162,2561,1552,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1552,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s18_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4162,2561,1552,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1552,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4162,2561,1552,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4162,2561,1552,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
theorem s18_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s18_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s18_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1552,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1552,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p90 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [2562,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
end ShanDenseSearch.Fano2435.Rep18
