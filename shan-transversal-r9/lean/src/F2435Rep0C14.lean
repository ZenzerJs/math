import F2435Rep0C13
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p70 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,8,0]),(10, #[0,0,0,0,0,3,0]),(3, #[0,0,0,0,4,6,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(12, #[0,0,10,11,0,0,14]),(9, #[0,0,0,0,0,0,0]),(9, #[12,0,0,0,0,0,0]),(5, #[13,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [2561,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p71 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [2562,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p72 : FanoMRV.Plan := #[(13, #[0,0,2,0,0,3,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [2576,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [2592,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
theorem s0_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s0_70 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_71 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s0_72 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_73 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p74 : FanoMRV.Plan := #[(2, #[2,9,0,0,11,13,0]),(14, #[0,0,3,0,0,0,0]),(10, #[0,0,0,0,0,4,0]),(3, #[0,0,0,0,5,7,0]),(4, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,14,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
end ShanDenseSearch.Fano2435.Rep0
