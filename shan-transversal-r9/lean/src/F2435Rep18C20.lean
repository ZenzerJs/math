import F2435Rep18C19
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p85 : FanoMRV.Plan := #[(2, #[0,2,0,9,0,14,0]),(4, #[0,0,0,3,6,7,0]),(16, #[0,0,0,0,0,0,4]),(9, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(13, #[0,0,0,0,0,0,0]),(15, #[10,0,0,0,0,12,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[15,0,0,0,0,18,0]),(15, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,17,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[19,0,0,0,0,0,0]),(13, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [580,2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
def p86 : FanoMRV.Plan := #[(2, #[0,2,0,9,0,19,0]),(12, #[3,0,0,0,8,0,0]),(15, #[0,4,0,0,0,0,6]),(8, #[0,0,0,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,11,14,0]),(16, #[0,0,12,0,0,0,0]),(4, #[0,0,13,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,15,17,0,0,0]),(4, #[0,0,16,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,18,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[20,0,0,0,0,0,0]),(8, #[0,0,0,0,0,21,0]),(12, #[0,0,0,0,22,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [4164,2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
theorem s18_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1552,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1552,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1552,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1552,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s18_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1552,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1552,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1552,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1552,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s18_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1552,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1552,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p88 : FanoMRV.Plan := #[(2, #[0,0,0,2,0,11,0]),(16, #[3,0,0,7,0,0,0]),(15, #[0,0,0,0,4,0,0]),(4, #[0,0,0,0,0,5,0]),(3, #[0,0,6,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(15, #[0,0,0,0,9,0,0]),(3, #[0,0,10,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[12,0,0,0,14,0,0]),(15, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [580,4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
end ShanDenseSearch.Fano2435.Rep18
