import F2435Rep10C27
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6160,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(8, #[2,0,8,0,0,0,0]),(15, #[0,0,3,0,0,6,0]),(10, #[0,0,0,4,0,0,0]),(13, #[5,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [6176,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [6176,4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
theorem s10_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [6145,6146,6148,6152,6160,6176,6208] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6146 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6146 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6148 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6148 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6152 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6152 = false := by decide +kernel
    simp [err] at ha
  · exact s10_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] 6208 = false := by decide +kernel
    simp [err] at ha
def p118 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(8, #[5,0,0,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q118 : FanoMRV.check 4 (block ps) p118 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q118
def p119 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(3, #[4,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q119 : FanoMRV.check 4 (block ps) p119 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q119
end ShanDenseSearch.Fano2435.Rep10
