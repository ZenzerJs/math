import F2435Rep14C11
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s14_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s14_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · exact s14_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p55 : FanoMRV.Plan := #[(12, #[2,0,0,0,0,4,0]),(13, #[0,0,0,0,0,3,0]),(14, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [2306,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q55
def p58 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,0,0]),(15, #[3,0,0,0,11,0,0]),(4, #[4,0,8,0,0,0,0]),(14, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,6,0,0]),(2, #[0,0,0,0,7,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,9,0,10]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,12,13]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,14,0]),(5, #[0,0,0,0,0,0,0])]
theorem q58 : FanoMRV.check 4 (block ps) p58 18 0 [274,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [274,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(13, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [2066,138,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2066,138,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p60 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,5,0]),(4, #[3,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(6, #[0,0,0,0,0,0,0]),(4, #[6,0,0,0,0,0,0]),(3, #[0,0,0,7,0,0,0]),(15, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep14
