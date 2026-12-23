import F2435Rep9C12
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [273,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(3, #[0,2,5,8,0,0,0]),(14, #[0,0,3,0,0,4,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[0,0,6,0,0,7,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[9,0,11,0,0,13,0]),(4, #[0,0,0,10,0,0,0]),(2, #[0,0,0,0,0,0,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(15, #[14,15,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,16,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [2065,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2065,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
def p60 : FanoMRV.Plan := #[(3, #[0,2,5,8,0,0,0]),(14, #[0,0,3,0,0,4,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[0,0,6,0,0,7,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[9,0,12,0,0,13,0]),(4, #[0,0,0,10,0,0,0]),(8, #[11,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,14,16,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,17,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q60 : FanoMRV.check 4 (block ps) p60 18 0 [4113,8225,2336,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
theorem s9_56 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 529 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 529 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 1041 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 1041 = false := by decide +kernel
    simp [err] at ha
  · exact s9_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8225,2336,1537,7,56,73,896,3200,12416,5376] 8209 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8225,2336,1537,7,56,73,896,3200,12416,5376] 8209 = false := by decide +kernel
    simp [err] at ha
theorem s9_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s9_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep9
