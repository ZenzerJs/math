import F2435Rep18C15
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s18_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s18_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p70 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,9,0]),(16, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,0,4,0]),(15, #[0,0,0,0,0,0,5]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,7,0]),(15, #[0,0,0,0,0,0,8]),(5, #[0,0,0,0,0,0,0]),(15, #[10,0,0,13,0,0,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,12]),(6, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,0,0]),(16, #[0,0,0,0,0,0,15]),(6, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [580,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p72 : FanoMRV.Plan := #[(3, #[0,0,0,2,9,16,0]),(15, #[3,0,6,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,10,0,0,0,0]),(13, #[11,13,0,0,0,0,0]),(4, #[0,0,0,0,0,12,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,14,0,0,0]),(8, #[15,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,17,0,0,0,0]),(12, #[18,20,0,0,0,0,0]),(4, #[0,0,0,0,19,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,21,0,0,0]),(9, #[22,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [4612,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(3, #[0,0,0,2,0,6,0]),(15, #[3,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [4624,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
def p74 : FanoMRV.Plan := #[(3, #[0,0,0,2,6,0,0]),(16, #[3,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [4640,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2116,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
end ShanDenseSearch.Fano2435.Rep18
