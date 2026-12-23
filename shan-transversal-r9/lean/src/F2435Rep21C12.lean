import F2435Rep21C11
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s21_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s21_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p63 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [2592,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
theorem s21_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2576 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2576 = false := by decide +kernel
    simp [err] at ha
  · exact s21_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p66 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(4, #[0,0,0,3,7,0,0]),(16, #[0,0,0,0,0,0,4]),(15, #[0,0,0,5,0,0,0]),(2, #[0,6,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,10,12,16,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,13]),(15, #[0,0,0,14,0,0,0]),(3, #[0,0,0,0,15,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,17]),(16, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [578,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
def p67 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(4, #[0,0,0,3,7,0,0]),(16, #[0,0,0,0,0,0,4]),(15, #[0,0,0,5,0,0,0]),(2, #[0,0,6,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,10,13,0,0]),(16, #[0,0,0,0,0,0,11]),(6, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,14]),(9, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [2114,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep21
