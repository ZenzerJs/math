import F2435Rep11C19
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 12 [148,276,532,1044,2068,4116,8212] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 148 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 148 = false := by decide +kernel
    simp [err] at ha
  · exact s11_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 532 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 532 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 1044 = false := by decide +kernel
    simp [err] at ha
  · exact s11_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p90 : FanoMRV.Plan := #[(14, #[2,0,0,0,7,0,0]),(3, #[3,0,0,0,5,6,0]),(10, #[0,0,0,4,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,10,0]),(12, #[9,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[11,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
def p91 : FanoMRV.Plan := #[(3, #[0,2,0,0,0,0,0]),(12, #[3,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q91 : FanoMRV.check 4 (block ps) p91 18 0 [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q91
def p92 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(3, #[3,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q92 : FanoMRV.check 4 (block ps) p92 18 0 [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q92
def p93 : FanoMRV.Plan := #[(12, #[2,0,0,0,5,0,0]),(3, #[3,0,0,0,0,4,0]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
end ShanDenseSearch.Fano2435.Rep11
