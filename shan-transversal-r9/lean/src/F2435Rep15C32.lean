import F2435Rep15C31
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q143 : FanoMRV.check 4 (block ps) p143 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_143 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q143
theorem s15_140 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_141 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s15_142 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_143 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p144 : FanoMRV.Plan := #[(9, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(16, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q144 : FanoMRV.check 4 (block ps) p144 18 0 [2320,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_144 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q144
theorem s15_139 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_140 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2312 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2312 = false := by decide +kernel
    simp [err] at ha
  · exact s15_144 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p147 : FanoMRV.Plan := #[(9, #[0,2,0,0,8,9,15]),(12, #[3,0,0,0,0,0,0]),(3, #[4,0,0,5,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[6,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,12,0]),(3, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,0,13,0,0,0]),(3, #[14,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,16]),(2, #[0,0,0,17,0,0,0]),(10, #[0,18,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q147 : FanoMRV.check 4 (block ps) p147 18 0 [161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep15
