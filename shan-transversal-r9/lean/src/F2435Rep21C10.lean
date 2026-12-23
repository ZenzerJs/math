import F2435Rep21C9
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p51 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,6,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [2576,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
def p52 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
theorem s21_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s21_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p55 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(4, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,5,0,0,0]),(2, #[0,6,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,10,12,0,16,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,13]),(16, #[0,0,0,14,0,0,0]),(3, #[0,0,0,0,0,15,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(15, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p56 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(4, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,5,0,0,0]),(2, #[0,0,6,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,10,0,13,0]),(15, #[0,0,0,0,0,0,11]),(5, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p57 : FanoMRV.Plan := #[(14, #[0,0,2,0,11,0,0]),(4, #[0,3,0,5,0,9,0]),(12, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,6]),(16, #[0,0,0,7,0,0,0]),(3, #[0,0,0,0,0,8,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,10]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,0,15,0]),(15, #[0,0,0,0,0,0,13]),(5, #[0,0,0,0,0,14,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
end ShanDenseSearch.Fano2435.Rep21
