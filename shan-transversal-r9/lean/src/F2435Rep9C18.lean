import F2435Rep9C17
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 12 [148,276,532,1044,2068,4116,8212] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 148 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 148 = false := by decide +kernel
    simp [err] at ha
  · exact s9_79 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 532 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 532 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 = false := by decide +kernel
    simp [err] at ha
  · exact s9_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_81 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p84 : FanoMRV.Plan := #[(14, #[2,0,0,0,13,0,0]),(3, #[0,3,0,0,4,9,0]),(4, #[0,0,0,0,0,0,0]),(4, #[5,0,0,0,8,0,0]),(8, #[6,0,0,0,0,0,0]),(9, #[0,0,0,0,0,7,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[10,0,0,0,0,12,0]),(8, #[0,0,0,0,0,11,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,14,16,0]),(3, #[0,0,0,0,15,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,17,0]),(8, #[0,0,0,0,0,0,0])]
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
def p85 : FanoMRV.Plan := #[(4, #[0,2,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
def p86 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(4, #[3,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
def p87 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(4, #[3,0,0,0,0,4,0]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q87 : FanoMRV.check 4 (block ps) p87 18 0 [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q87
end ShanDenseSearch.Fano2435.Rep9
