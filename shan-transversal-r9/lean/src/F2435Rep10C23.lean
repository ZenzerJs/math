import F2435Rep10C22
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s10_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p95 : FanoMRV.Plan := #[(6, #[2,0,0,12,0,0,0]),(10, #[3,0,0,0,5,10,0]),(13, #[0,0,0,4,0,0,0]),(3, #[0,0,0,0,0,0,0]),(14, #[6,0,0,0,0,8,0]),(4, #[0,0,0,0,0,7,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(10, #[13,0,0,0,18,21,0]),(13, #[14,0,0,0,0,0,0]),(4, #[0,0,0,0,0,15,0]),(8, #[0,0,0,16,0,0,0]),(16, #[0,0,0,0,0,17,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,19,0,0]),(13, #[0,0,0,0,0,0,20]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,22,0]),(8, #[0,0,0,0,0,0,0])]
theorem q95 : FanoMRV.check 4 (block ps) p95 18 0 [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q95
theorem s10_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s10_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s10_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep10
