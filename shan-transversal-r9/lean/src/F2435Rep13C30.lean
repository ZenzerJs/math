import F2435Rep13C29
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s13_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
theorem s13_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_120 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p133 : FanoMRV.Plan := #[(8, #[0,2,0,0,8,9,15]),(13, #[3,0,0,0,0,0,0]),(3, #[4,0,0,5,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[6,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(3, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,0,13,0,0,0]),(3, #[14,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(4, #[0,0,0,17,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q133 : FanoMRV.check 4 (block ps) p133 18 0 [145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_133 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q133
def p135 : FanoMRV.Plan := #[(12, #[2,0,0,0,7,0,0]),(14, #[0,0,0,0,3,5,0]),(9, #[4,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q135 : FanoMRV.check 4 (block ps) p135 18 0 [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_135 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q135
def p136 : FanoMRV.Plan := #[(8, #[2,0,0,0,7,0,0]),(10, #[0,0,0,0,3,5,0]),(13, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q136 : FanoMRV.check 4 (block ps) p136 18 0 [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep13
