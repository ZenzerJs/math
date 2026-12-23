import F2435Rep21C13
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s21_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
theorem s21_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s21_72 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s21_73 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1568,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1568,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p74 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [2576,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
theorem s21_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_70 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_71 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
theorem s21_0 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 0 [1537,1538,1540,1544,1552,1568,1600] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s21_1 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [7,56,73,896,3200,12416,5376] 1600 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [7,56,73,896,3200,12416,5376] 1600 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep21
