import F2435Rep11C14
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p66 : FanoMRV.Plan := #[(3, #[0,2,8,14,19,0,0]),(13, #[3,0,0,6,0,0,0]),(8, #[4,0,0,0,0,0,0]),(14, #[0,0,0,5,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[7,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[9,0,0,12,0,0,0]),(12, #[10,0,0,0,0,0,0]),(10, #[0,0,0,11,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[13,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(16, #[15,0,0,18,0,0,0]),(4, #[0,16,17,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4113,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
theorem s11_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s11_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 8209 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 8209 = false := by decide +kernel
    simp [err] at ha
theorem s11_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s11_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep11
