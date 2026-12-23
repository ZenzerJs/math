import F2435Rep5C15
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s5_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s5_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
theorem s5_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p74 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q74 : FanoMRV.check 4 (block ps) p74 18 0 [2562,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q74
def p75 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [2564,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
def p76 : FanoMRV.Plan := #[(15, #[0,0,0,0,2,9,0]),(16, #[0,0,0,0,0,3,0]),(3, #[0,0,0,0,0,4,0]),(10, #[5,7,0,0,0,0,0]),(14, #[0,6,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,10,0,0,0,0]),(3, #[0,11,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q76 : FanoMRV.check 4 (block ps) p76 18 0 [2568,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
end ShanDenseSearch.Fano2435.Rep5
