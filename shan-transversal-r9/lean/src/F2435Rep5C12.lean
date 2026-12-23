import F2435Rep5C11
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s5_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s5_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p57 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,18,0]),(14, #[0,0,3,0,0,7,0]),(10, #[0,0,0,0,0,4,0]),(3, #[0,0,0,5,0,0,0]),(7, #[0,0,0,0,6,0,0]),(5, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,8,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,14,0,0,15,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(9, #[0,0,0,0,17,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,19,0,0,20,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,21,0,0,0,0]),(8, #[0,0,0,0,22,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
def p58 : FanoMRV.Plan := #[(2, #[2,7,0,0,9,11,0]),(14, #[0,0,3,0,0,0,0]),(10, #[0,0,0,0,0,4,0]),(3, #[0,0,0,5,0,0,0]),(12, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,8,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,10,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,12,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,17,0]),(14, #[0,0,3,0,0,6,0]),(10, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,7,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,14,0,0,15,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,18,0,0,19,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,20,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
end ShanDenseSearch.Fano2435.Rep5
