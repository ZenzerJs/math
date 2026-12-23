import F2435Rep8C10
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s8_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [2592,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
theorem s8_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s8_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s8_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p54 : FanoMRV.Plan := #[(10, #[0,0,2,0,0,8,0]),(14, #[0,0,0,0,0,3,0]),(15, #[4,0,0,6,0,0,0]),(16, #[0,0,0,5,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [2561,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
def p55 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [2564,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p56 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [2576,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p57 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [2592,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
end ShanDenseSearch.Fano2435.Rep8
