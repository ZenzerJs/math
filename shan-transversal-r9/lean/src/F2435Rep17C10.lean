import F2435Rep17C9
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p47 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,12,0]),(4, #[0,0,3,0,0,6,0]),(9, #[0,0,0,4,0,0,0]),(16, #[5,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[7,0,0,9,0,0,0]),(8, #[0,0,0,8,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,10]),(8, #[0,0,0,11,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,13,0,16,0,0]),(8, #[0,0,0,14,0,0,0]),(15, #[15,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[17,0,0,19,0,0,0]),(9, #[0,0,0,18,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,20]),(9, #[0,0,0,21,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [4164,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
theorem s17_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s17_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p49 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,11,0]),(2, #[0,3,0,0,0,6,0]),(13, #[0,0,0,4,0,0,0]),(16, #[0,0,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,7,0,0,9]),(13, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,0,0]),(2, #[0,12,0,0,15,0,0]),(12, #[0,0,0,13,0,0,0]),(15, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,16,0,0,18]),(12, #[0,0,0,0,0,0,17]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,19,0,0,0]),(5, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [580,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
def p51 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,8,0]),(15, #[3,0,0,6,0,0,0]),(7, #[4,0,0,0,0,0,0]),(9, #[0,0,0,5,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[9,0,0,11,0,0,0]),(13, #[0,0,0,10,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,12,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [8720,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8720,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(2, #[0,2,0,0,8,0,0]),(16, #[3,0,0,6,0,0,0]),(7, #[4,0,0,0,0,0,0]),(8, #[0,0,0,5,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,7,0]),(8, #[0,0,0,0,0,0,0]),(16, #[9,0,0,11,0,0,0]),(12, #[0,0,0,10,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,12,0]),(15, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [8736,4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep17
