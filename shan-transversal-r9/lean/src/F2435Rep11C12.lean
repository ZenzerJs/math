import F2435Rep11C11
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s11_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 8225 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 8225 = false := by decide +kernel
    simp [err] at ha
theorem s11_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s11_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_46 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p53 : FanoMRV.Plan := #[(3, #[0,2,6,10,0,0,0]),(13, #[0,0,0,3,0,0,5]),(14, #[0,0,0,0,0,0,4]),(8, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,7,0,0,9]),(10, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(16, #[0,0,0,11,0,0,17]),(15, #[12,0,0,0,15,0,16]),(2, #[0,13,14,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [273,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
def p54 : FanoMRV.Plan := #[(4, #[0,2,4,6,0,0,0]),(13, #[0,0,0,0,0,0,3]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,5]),(10, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(15, #[0,8,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q54 : FanoMRV.check 4 (block ps) p54 18 0 [2065,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_54 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,161,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q54
def p55 : FanoMRV.Plan := #[(9, #[0,0,2,3,0,6,9]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[7,0,0,0,0,0,0]),(4, #[8,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,10]),(2, #[0,0,0,11,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q55 : FanoMRV.check 4 (block ps) p55 18 0 [4113,161,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep11
