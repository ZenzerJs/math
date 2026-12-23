import F2435Rep11C24
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · exact s11_107 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 8225 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 8225 = false := by decide +kernel
    simp [err] at ha
theorem s11_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · exact s11_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,4609,2305,1544,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s11_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p109 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,9]),(6, #[0,0,0,0,0,0,3]),(15, #[0,0,4,0,0,6,0]),(7, #[0,0,0,0,0,0,5]),(11, #[0,0,0,0,0,0,0]),(4, #[0,7,8,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(6, #[0,0,0,10,0,0,0]),(10, #[11,0,0,0,14,15,0]),(14, #[0,0,0,0,12,13,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q109 : FanoMRV.check 4 (block ps) p109 18 0 [145,8464,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,8464,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q109
def p110 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,10]),(6, #[3,0,0,0,0,0,5]),(10, #[4,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,6,8,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(8, #[0,0,0,0,0,0,0]),(6, #[11,0,0,0,0,0,0]),(10, #[12,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep11
