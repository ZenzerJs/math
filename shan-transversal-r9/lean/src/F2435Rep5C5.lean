import F2435Rep5C4
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s5_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s5_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s5_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_21 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p23 : FanoMRV.Plan := #[(2, #[0,2,7,12,19,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,8,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,10,0,0,0,0]),(8, #[0,0,0,0,11,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,13,0,0,17,0]),(15, #[0,0,0,0,0,14,0]),(3, #[15,0,0,0,0,0,0]),(5, #[0,0,0,0,16,0,0]),(7, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,18,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,20,0,0,21,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,22,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
def p24 : FanoMRV.Plan := #[(2, #[0,2,4,6,11,0,0]),(13, #[0,0,3,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,7,0,0,0,0]),(15, #[0,0,0,0,0,8,0]),(3, #[9,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
def p25 : FanoMRV.Plan := #[(2, #[0,2,6,10,17,0,0]),(13, #[0,0,3,0,0,4,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,14,0]),(15, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,18,0,0,19,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,20,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
end ShanDenseSearch.Fano2435.Rep5
