import F2435Rep10C18
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s10_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 4164 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 4164 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p82 : FanoMRV.Plan := #[(12, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(13, #[2,0,0,0,8,0,0]),(16, #[0,0,0,0,3,5,0]),(8, #[4,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,7,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
def p84 : FanoMRV.Plan := #[(12, #[2,0,0,0,8,0,0]),(15, #[0,0,0,0,3,5,0]),(9, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,7,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
end ShanDenseSearch.Fano2435.Rep10
