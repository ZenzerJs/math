import F2435Rep21C6
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [2592,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
theorem s21_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · exact s21_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p41 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,8,0]),(16, #[0,0,0,3,0,0,5]),(9, #[0,0,0,0,0,0,4]),(5, #[0,0,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(6, #[0,0,0,0,0,7,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,9,0,0,11]),(8, #[0,0,0,0,0,0,10]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,12,0,0,0]),(5, #[0,0,0,0,0,13,0]),(3, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [2116,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p42 : FanoMRV.Plan := #[(4, #[0,0,2,0,6,12,0]),(8, #[0,0,0,3,0,0,5]),(9, #[0,0,0,0,0,0,4]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[7,0,0,9,0,0,0]),(3, #[0,0,0,8,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,10]),(3, #[0,0,0,11,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,13,0,0,15]),(16, #[14,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,16,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4164,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
theorem s21_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 14 [196,324,580,1092,2116,4164,8260] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 196 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 196 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 324 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 324 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 580 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 580 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 1092 = false := by decide +kernel
    simp [err] at ha
  · exact s21_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [578,2561,1544,7,56,73,896,3200,12416,5376] 8260 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep21
