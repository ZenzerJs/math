import F2435Rep14C17
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9232,8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
def p89 : FanoMRV.Plan := #[(12, #[2,5,0,0,0,0,0]),(15, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [9248,8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9248,8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
theorem s14_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [9217,9218,9220,9224,9232,9248,9280] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2312,1540,7,56,73,896,3200,12416,5376] 9220 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2312,1540,7,56,73,896,3200,12416,5376] 9220 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8204,2312,1540,7,56,73,896,3200,12416,5376] 9224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2312,1540,7,56,73,896,3200,12416,5376] 9224 = false := by decide +kernel
    simp [err] at ha
  · exact s14_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2312,1540,7,56,73,896,3200,12416,5376] 9280 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2312,1540,7,56,73,896,3200,12416,5376] 9280 = false := by decide +kernel
    simp [err] at ha
theorem s14_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s14_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep14
