import F2435Rep15C12
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [8209,4129,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
theorem s15_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_53 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_54 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s15_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2336,1537,7,56,73,896,3200,12416,5376] 4113 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2336,1537,7,56,73,896,3200,12416,5376] 4113 = false := by decide +kernel
    simp [err] at ha
  · exact s15_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p63 : FanoMRV.Plan := #[(3, #[0,2,4,6,18,0,0]),(12, #[0,0,0,0,0,0,3]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,7]),(16, #[0,0,8,13,0,0,0]),(4, #[0,9,11,0,0,0,0]),(2, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,12,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,14,16,0,0,0,0]),(2, #[0,0,15,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,17,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,19,20,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,21,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
theorem s15_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s15_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep15
