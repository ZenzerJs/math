import F2435Rep11C26
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · exact s11_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 8225 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8480,4609,2305,1544,7,56,73,896,3200,12416,5376] 8225 = false := by decide +kernel
    simp [err] at ha
theorem s11_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · exact s11_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p114 : FanoMRV.Plan := #[(3, #[0,2,0,3,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,4,14,0]),(7, #[5,0,0,0,8,0,0]),(11, #[0,0,0,0,0,6,0]),(5, #[0,0,0,0,0,7,0]),(6, #[0,0,0,0,0,0,0]),(11, #[9,0,0,0,0,11,0]),(15, #[10,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,13,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[15,0,0,0,19,0,0]),(11, #[0,0,0,0,16,0,0]),(4, #[0,0,0,0,17,18,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(11, #[20,0,0,0,0,0,0]),(15, #[21,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [4610,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
end ShanDenseSearch.Fano2435.Rep11
