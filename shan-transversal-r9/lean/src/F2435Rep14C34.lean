import F2435Rep14C33
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_155 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 3 [9217,9218,9220,9224,9232,9248,9280] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [8209,2305,1552,7,56,73,896,3200,12416,5376] 9217 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2305,1552,7,56,73,896,3200,12416,5376] 9217 = false := by decide +kernel
    simp [err] at ha
  · exact s14_156 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_157 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_158 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2305,1552,7,56,73,896,3200,12416,5376] 9232 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2305,1552,7,56,73,896,3200,12416,5376] 9232 = false := by decide +kernel
    simp [err] at ha
  · exact s14_159 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2305,1552,7,56,73,896,3200,12416,5376] 9280 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2305,1552,7,56,73,896,3200,12416,5376] 9280 = false := by decide +kernel
    simp [err] at ha
theorem s14_144 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_145 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s14_150 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_155 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p160 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(16, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q160 : FanoMRV.check 4 (block ps) p160 18 0 [2320,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_160 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q160
end ShanDenseSearch.Fano2435.Rep14
