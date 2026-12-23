import F2435Rep14C30
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_132 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_133 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s14_138 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
theorem s14_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_120 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_132 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p146 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,0,0]),(10, #[3,0,0,0,11,0,0]),(4, #[0,0,0,4,0,8,0]),(16, #[0,0,0,0,0,0,5]),(15, #[0,0,0,0,6,0,0]),(2, #[0,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,9,0,10]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,12,13]),(3, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,14,0]),(7, #[0,0,0,0,0,0,0])]
theorem q146 : FanoMRV.check 4 (block ps) p146 18 0 [274,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_146 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [274,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q146
def p147 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,0])]
theorem q147 : FanoMRV.check 4 (block ps) p147 18 0 [2066,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_147 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2066,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q147
def p148 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,5,0]),(4, #[0,0,0,3,0,0,0]),(16, #[0,0,0,0,0,0,4]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,6,0,0,0]),(3, #[7,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q148 : FanoMRV.check 4 (block ps) p148 18 0 [4114,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4114,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q148
end ShanDenseSearch.Fano2435.Rep14
