import F2435Rep20C12
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s20_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s20_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p59 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,9,0]),(16, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,0,4,0]),(15, #[0,0,0,0,0,0,5]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,7,0]),(15, #[0,0,0,0,0,0,8]),(5, #[0,0,0,0,0,0,0]),(15, #[10,0,0,13,0,0,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,12]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,0,0]),(16, #[0,0,0,0,0,0,15]),(6, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [580,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p60 : FanoMRV.Plan := #[(3, #[0,0,0,0,2,6,0]),(11, #[0,0,0,0,0,0,3]),(15, #[0,0,4,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,7]),(16, #[0,0,8,0,0,0,0]),(4, #[0,9,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q60 : FanoMRV.check 4 (block ps) p60 18 0 [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
end ShanDenseSearch.Fano2435.Rep20
