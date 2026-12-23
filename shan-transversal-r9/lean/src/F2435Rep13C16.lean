import F2435Rep13C15
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q73
def p74 : FanoMRV.Plan := #[(12, #[2,0,0,0,7,0,0]),(15, #[0,0,0,0,3,5,0]),(9, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
theorem s13_70 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_71 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_72 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s13_73 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p75 : FanoMRV.Plan := #[(3, #[2,3,0,0,4,5,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
theorem s13_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_69 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s13_70 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep13
