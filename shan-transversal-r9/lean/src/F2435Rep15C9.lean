import F2435Rep15C8
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p42 : FanoMRV.Plan := #[(3, #[0,2,4,6,0,18,0]),(13, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,0,8,13,0,0,0]),(4, #[0,9,11,0,0,0,0]),(2, #[0,0,10,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,12,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,14,16,0,0,0,0]),(2, #[0,0,15,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,17,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,19,20,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,21,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
theorem s15_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s15_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p46 : FanoMRV.Plan := #[(13, #[0,0,0,2,0,0,4]),(14, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q46 : FanoMRV.check 4 (block ps) p46 18 0 [8450,273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q46
def p47 : FanoMRV.Plan := #[(9, #[0,0,0,2,0,0,4]),(10, #[0,0,0,0,0,0,3]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [8452,273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
def p48 : FanoMRV.Plan := #[(16, #[0,0,0,2,0,0,13]),(15, #[3,0,0,0,7,0,11]),(9, #[0,0,4,0,0,0,5]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,6,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,0,0]),(9, #[0,0,9,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(7, #[0,0,0,12,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[14,0,0,0,17,0,0]),(9, #[0,0,15,16,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,18,0,0]),(9, #[0,0,19,20,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [8456,273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
end ShanDenseSearch.Fano2435.Rep15
