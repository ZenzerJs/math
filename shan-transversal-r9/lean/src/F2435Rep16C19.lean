import F2435Rep16C18
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s16_90 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [268,138,2306,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p92 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q92 : FanoMRV.check 4 (block ps) p92 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q92
def p93 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,10]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(4, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(3, #[12,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
def p94 : FanoMRV.Plan := #[(2, #[2,0,0,0,7,12,0]),(4, #[0,0,0,0,3,5,0]),(9, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(15, #[0,0,0,0,0,0,0]),(4, #[8,0,0,0,0,11,0]),(10, #[0,0,0,0,0,0,9]),(9, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[13,0,0,0,16,0,0]),(10, #[0,0,0,0,0,0,14]),(8, #[0,0,0,15,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q94 : FanoMRV.check 4 (block ps) p94 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q94
end ShanDenseSearch.Fano2435.Rep16
