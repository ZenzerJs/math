import F2435Rep21C7
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p44 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,8,0]),(16, #[0,0,0,3,0,0,5]),(13, #[0,0,0,0,0,0,4]),(5, #[0,0,0,0,0,0,0]),(13, #[0,0,0,6,0,0,0]),(6, #[0,0,0,0,0,7,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,9,0,0,11]),(12, #[0,0,0,0,0,0,10]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,12,0,0,0]),(5, #[0,0,0,0,0,13,0]),(3, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [580,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
def p45 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,12,0]),(15, #[3,0,0,9,0,0,0]),(2, #[0,0,0,4,7,0,0]),(7, #[5,0,0,0,0,0,0]),(11, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(5, #[0,0,0,8,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,10,0,0]),(5, #[11,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[13,0,0,19,0,0,0]),(2, #[0,0,0,14,0,17,0]),(7, #[15,0,0,0,0,0,0]),(11, #[0,16,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(6, #[0,0,0,18,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,20,0]),(6, #[21,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q45 : FanoMRV.check 4 (block ps) p45 18 0 [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_45 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q45
theorem s21_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · exact s21_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 2116 = false := by decide +kernel
    simp [err] at ha
  · exact s21_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2114,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
def p47 : FanoMRV.Plan := #[(4, #[0,2,0,0,6,12,0]),(12, #[0,0,0,3,0,0,5]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[7,0,0,9,0,0,0]),(3, #[0,0,0,8,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,10]),(3, #[0,0,0,11,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,13,0,0,15]),(16, #[14,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,16,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [580,4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [580,4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
def p48 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,11,0]),(15, #[3,0,0,8,0,0,0]),(2, #[0,0,0,4,6,0,0]),(7, #[0,5,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(5, #[0,0,0,7,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,9,0,0]),(16, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[12,0,0,17,0,0,0]),(2, #[0,0,0,13,0,15,0]),(7, #[0,14,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(6, #[0,0,0,16,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,18,0]),(15, #[0,0,19,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep21
