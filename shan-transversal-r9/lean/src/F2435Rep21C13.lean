import F2435Rep21C12
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s21_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
def p68 : FanoMRV.Plan := #[(14, #[0,0,2,0,11,0,0]),(4, #[0,3,0,5,9,0,0]),(13, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,6]),(15, #[0,0,0,7,0,0,0]),(3, #[0,0,0,0,8,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,12,15,0,0]),(16, #[0,0,0,0,0,0,13]),(6, #[0,0,0,0,0,14,0]),(2, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,16]),(9, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [4162,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
theorem s21_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s21_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s21_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p69 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [2562,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
def p70 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q70 : FanoMRV.check 4 (block ps) p70 18 0 [2564,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q70
def p72 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,2,0]),(4, #[3,10,12,0,0,0,0]),(3, #[0,4,7,0,0,0,0]),(10, #[0,0,0,5,0,0,0]),(12, #[0,0,0,0,0,0,6]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,8,0,0,0]),(8, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [592,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
def p73 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,0,0]),(4, #[3,10,12,0,0,0,0]),(2, #[4,6,8,0,0,0,0]),(10, #[0,0,5,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,7,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,9,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [4176,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep21
