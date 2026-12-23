import F2435Rep14C24
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p118 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q118 : FanoMRV.check 4 (block ps) p118 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q118
theorem s14_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s14_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s14_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p119 : FanoMRV.Plan := #[(3, #[2,0,7,0,17,20,0]),(14, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,5,6,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[0,8,13,0,0,0,0]),(8, #[9,0,0,11,0,0,0]),(9, #[0,0,0,10,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[12,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[14,0,0,0,15,16,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,18,0,0,0,0,19]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,21,0,0,0,0,22]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q119 : FanoMRV.check 4 (block ps) p119 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_119 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q119
theorem s14_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s14_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep14
