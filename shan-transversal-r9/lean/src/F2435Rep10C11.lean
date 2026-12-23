import F2435Rep10C10
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s10_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4624 = false := by decide +kernel
    simp [err] at ha
  · exact s10_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p46 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,17,0]),(13, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,0,8,13,0,0,0]),(2, #[0,9,11,0,0,0,0]),(11, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,12,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[14,0,0,0,0,0,0]),(7, #[0,15,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,18,19,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q46 : FanoMRV.check 4 (block ps) p46 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q46
theorem s10_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s10_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p49 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,13,16]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(10, #[5,0,11,0,0,0,0]),(4, #[0,0,0,6,8,0,0]),(15, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(11, #[0,9,0,0,0,0,0]),(3, #[0,0,0,10,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[14,0,0,0,0,15,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
end ShanDenseSearch.Fano2435.Rep10
