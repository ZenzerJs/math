import F2435Rep18C12
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4176,2568,1540,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1540,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1540,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1540,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s18_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1540,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1540,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s18_55 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4176,2568,1540,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1540,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4176,2568,1540,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4176,2568,1540,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
theorem s18_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s18_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s18_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p56 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [2576,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p57 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [2592,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
end ShanDenseSearch.Fano2435.Rep18
