import F2435Rep21C4
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s21_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
theorem s21_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s21_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p29 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,2,0]),(4, #[0,0,0,3,10,12,0]),(3, #[0,0,0,0,4,7,0]),(15, #[0,0,0,5,0,0,0]),(9, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,8,0,0,0]),(8, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [578,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,0,0]),(4, #[0,0,0,3,10,12,0]),(2, #[0,0,0,4,6,8,0]),(15, #[0,0,5,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,9,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
theorem s21_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s21_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · exact s21_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p31 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [2562,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep21
