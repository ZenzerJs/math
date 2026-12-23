import F2435Rep9C18
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s9_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2312,1540,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p88 : FanoMRV.Plan := #[(12, #[2,7,0,0,13,14,0]),(13, #[0,3,0,0,4,5,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,6,0]),(16, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(15, #[9,0,0,0,0,0,0]),(5, #[0,0,0,10,0,0,0]),(14, #[0,0,0,0,11,0,0]),(6, #[0,12,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[15,0,0,0,21,0,0]),(9, #[16,0,0,0,0,20,0]),(3, #[17,0,0,0,0,18,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,19]),(5, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q88 : FanoMRV.check 4 (block ps) p88 18 0 [8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q88
theorem s9_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s9_83 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep9
