import F2435Rep7C4
namespace ShanDenseSearch.Fano2435.Rep7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s7_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s7_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 2576 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 2576 = false := by decide +kernel
    simp [err] at ha
  · exact s7_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2320,1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2320,1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p24 : FanoMRV.Plan := #[(2, #[0,2,4,6,0,11,0]),(12, #[0,0,3,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,7,0,0,0,0]),(16, #[0,0,0,0,0,8,0]),(3, #[9,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,12,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
def p25 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,17,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,14,0]),(16, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,18,0,0,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
theorem s7_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s7_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 273 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 273 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2320,1537,7,56,73,896,3200,12416,5376] 2065 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2320,1537,7,56,73,896,3200,12416,5376] 2065 = false := by decide +kernel
    simp [err] at ha
  · exact s7_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p28 : FanoMRV.Plan := #[(13, #[0,0,2,0,0,3,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [2562,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep7
