import F2435Rep1C10
namespace ShanDenseSearch.Fano2435.Rep1
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s1_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1540,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1540,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1540,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1540,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1540,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1540,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1540,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1540,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · exact s1_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s1_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · exact s1_45 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p56 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,6,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,7,0,8,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q56 : FanoMRV.check 4 (block ps) p56 18 0 [2562,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s1_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q56
def p57 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,6,0]),(8, #[0,0,3,0,0,4,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q57 : FanoMRV.check 4 (block ps) p57 18 0 [2564,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s1_57 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q57
def p58 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,6,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [2576,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep1
