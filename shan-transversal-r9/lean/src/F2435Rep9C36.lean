import F2435Rep9C35
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_156 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s9_157 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_158 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_159 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s9_160 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2305,1552,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p161 : FanoMRV.Plan := #[(8, #[2,7,0,0,13,14,0]),(12, #[0,3,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,6,0]),(14, #[0,0,0,0,0,0,0]),(13, #[8,0,0,0,0,0,0]),(10, #[9,0,0,0,0,0,0]),(7, #[0,0,0,10,0,0,0]),(15, #[0,0,0,0,11,0,0]),(11, #[0,12,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,15,0,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[17,0,0,0,0,21,0]),(3, #[0,0,18,20,0,0,0]),(16, #[0,0,0,0,0,0,19]),(7, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q161 : FanoMRV.check 4 (block ps) p161 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_161 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q161
theorem s9_150 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_151 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s9_156 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_161 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p162 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(16, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q162 : FanoMRV.check 4 (block ps) p162 18 0 [2320,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_162 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q162
end ShanDenseSearch.Fano2435.Rep9
