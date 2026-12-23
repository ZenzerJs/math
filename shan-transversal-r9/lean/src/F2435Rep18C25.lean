import F2435Rep18C24
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s18_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s18_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1568,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1568,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p106 : FanoMRV.Plan := #[(2, #[0,0,0,2,11,0,0]),(15, #[3,0,0,7,0,0,0]),(16, #[0,0,0,0,4,0,0]),(4, #[0,0,0,0,5,0,0]),(3, #[0,0,6,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(16, #[0,0,0,0,9,0,0]),(3, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[12,0,0,0,14,0,0]),(16, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [580,4162,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
def p107 : FanoMRV.Plan := #[(2, #[0,0,2,9,19,0,0]),(9, #[3,0,0,0,8,0,0]),(16, #[0,4,0,0,0,0,6]),(8, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,11,16,0]),(15, #[0,0,12,14,0,0,0]),(4, #[0,13,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,17,0,0,0,0]),(4, #[0,18,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[20,0,0,0,0,0,0]),(9, #[0,0,0,0,21,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [2116,4162,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
end ShanDenseSearch.Fano2435.Rep18
