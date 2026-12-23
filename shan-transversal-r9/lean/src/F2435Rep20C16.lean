import F2435Rep20C15
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s20_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1552,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1552,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p71 : FanoMRV.Plan := #[(3, #[0,2,0,12,0,18,0]),(2, #[0,3,0,6,0,11,0]),(9, #[4,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[7,0,0,0,0,9,0]),(4, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,15,0]),(13, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0]),(5, #[0,16,0,0,0,0,17]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,19,20,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [580,2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p72 : FanoMRV.Plan := #[(3, #[0,0,0,2,0,6,0]),(8, #[0,0,0,0,0,3,4]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,7]),(13, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [4164,2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
end ShanDenseSearch.Fano2435.Rep20
