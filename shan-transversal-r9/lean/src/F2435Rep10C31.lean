import F2435Rep10C30
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q130 : FanoMRV.check 4 (block ps) p130 18 0 [6145,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_130 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6145,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q130
def p131 : FanoMRV.Plan := #[(13, #[2,0,8,0,0,0,0]),(16, #[0,0,3,0,0,6,0]),(14, #[0,0,0,4,0,0,0]),(8, #[5,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q131 : FanoMRV.check 4 (block ps) p131 18 0 [6160,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_131 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6160,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q131
def p132 : FanoMRV.Plan := #[(12, #[2,0,8,0,0,0,0]),(15, #[0,0,3,0,0,6,0]),(14, #[0,0,0,4,0,0,0]),(9, #[5,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q132 : FanoMRV.check 4 (block ps) p132 18 0 [6176,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_132 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6176,4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q132
theorem s10_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [6145,6146,6148,6152,6160,6176,6208] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_130 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6146 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6148 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6148 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6152 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6152 = false := by decide +kernel
    simp [err] at ha
  · exact s10_131 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_132 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] 6208 = false := by decide +kernel
    simp [err] at ha
def p133 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q133 : FanoMRV.check 4 (block ps) p133 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_133 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q133
def p134 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q134 : FanoMRV.check 4 (block ps) p134 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_134 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q134
end ShanDenseSearch.Fano2435.Rep10
