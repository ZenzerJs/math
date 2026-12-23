import F2435Rep17C15
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s17_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s17_70 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_71 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p72 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q72 : FanoMRV.check 4 (block ps) p72 18 0 [2592,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_72 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q72
theorem s17_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s17_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2576 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2576 = false := by decide +kernel
    simp [err] at ha
  · exact s17_72 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p75 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,10,0]),(4, #[0,0,0,3,8,0,0]),(16, #[0,0,0,0,0,0,4]),(2, #[0,0,5,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(3, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,9]),(16, #[0,0,0,0,0,0,0]),(2, #[0,0,0,11,15,0,0]),(4, #[0,0,12,0,14,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,16,17,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [578,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
def p76 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,10,0]),(4, #[0,0,0,3,8,0,0]),(16, #[0,0,0,0,0,0,4]),(2, #[0,5,0,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(3, #[0,0,7,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,9]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,11,15,0,0]),(16, #[0,0,0,0,0,0,12]),(2, #[0,13,0,0,0,0,0]),(6, #[0,0,0,0,0,14,0]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,16]),(9, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [2114,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep17
