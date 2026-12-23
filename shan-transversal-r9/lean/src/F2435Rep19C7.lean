import F2435Rep19C6
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p34 : FanoMRV.Plan := #[(2, #[0,0,0,2,9,16,0]),(3, #[0,0,0,0,3,6,0]),(16, #[0,0,0,4,0,0,0]),(13, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,0,7,0,0,0]),(12, #[0,0,0,0,0,0,8]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,0,10,0,14,0]),(16, #[0,0,0,11,0,0,0]),(4, #[0,0,0,0,0,12,0]),(15, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,17,21,0,0]),(15, #[0,0,0,18,0,0,0]),(4, #[0,0,0,0,19,0,0]),(16, #[0,0,0,0,0,0,20]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,22]),(8, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [4164,578,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
theorem s19_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s19_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1540,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1540,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p35 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,0,0]),(2, #[0,0,0,3,8,15,0]),(3, #[0,0,0,0,4,6,0]),(13, #[0,0,0,0,0,0,5]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,9,0,13,0]),(13, #[10,0,0,0,0,12,0]),(8, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,16,20,0,0]),(12, #[17,0,0,0,0,19,0]),(9, #[0,0,0,18,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,21]),(8, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
end ShanDenseSearch.Fano2435.Rep19
