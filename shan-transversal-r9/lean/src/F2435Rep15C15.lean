import F2435Rep15C14
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s15_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s15_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2305 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2305 = false := by decide +kernel
    simp [err] at ha
  · exact s15_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s15_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p71 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(9, #[0,0,0,0,0,3,0]),(10, #[0,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q71 : FanoMRV.check 4 (block ps) p71 18 0 [2308,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_71 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q71
def p73 : FanoMRV.Plan := #[(12, #[0,2,0,0,8,9,15]),(9, #[3,0,0,0,0,0,0]),(3, #[4,0,0,7,0,0,0]),(15, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,12,0]),(3, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[13,0,0,0,0,0,0]),(3, #[0,0,0,14,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(2, #[17,0,0,0,0,0,0]),(15, #[0,18,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q73 : FanoMRV.check 4 (block ps) p73 18 0 [140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
end ShanDenseSearch.Fano2435.Rep15
