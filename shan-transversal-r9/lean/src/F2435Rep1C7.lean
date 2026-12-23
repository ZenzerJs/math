import F2435Rep1C6
namespace ShanDenseSearch.Fano2435.Rep1
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s1_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
theorem s1_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2336,1537,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2336,1537,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2336,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2336,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2336,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2336,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2336,1537,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2336,1537,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · exact s1_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s1_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s1_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s1_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p35 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s1_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
def p38 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,7,0]),(14, #[0,0,0,0,0,3,0]),(4, #[0,0,4,0,0,0,0]),(3, #[0,0,0,5,0,0,0]),(15, #[6,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(14, #[0,0,8,0,0,0,0]),(4, #[0,0,0,0,9,10,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [2561,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s1_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
def p39 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [2564,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s1_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
end ShanDenseSearch.Fano2435.Rep1
