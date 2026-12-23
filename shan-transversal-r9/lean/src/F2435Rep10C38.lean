import F2435Rep10C37
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_150 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s10_151 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_152 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_153 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s10_156 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p157 : FanoMRV.Plan := #[(4, #[0,2,3,4,0,5,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q157 : FanoMRV.check 4 (block ps) p157 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_157 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q157
theorem s10_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_149 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1552,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1552,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1552,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1552,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1552,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1552,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1552,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1552,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · exact s10_150 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_157 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p158 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(16, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q158 : FanoMRV.check 4 (block ps) p158 18 0 [2320,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_158 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q158
end ShanDenseSearch.Fano2435.Rep10
