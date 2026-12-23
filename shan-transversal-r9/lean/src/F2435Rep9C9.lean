import F2435Rep9C8
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
def p41 : FanoMRV.Plan := #[(3, #[0,2,5,8,0,0,0]),(14, #[0,0,3,0,0,4,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,6,0,0,7,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[9,0,11,0,0,13,0]),(4, #[0,0,0,10,0,0,0]),(2, #[0,0,0,0,0,0,0]),(7, #[0,0,12,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(16, #[14,15,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [2081,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p42 : FanoMRV.Plan := #[(3, #[0,2,5,8,0,0,0]),(14, #[0,0,3,0,0,4,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,6,0,0,7,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[9,0,12,0,0,13,0]),(4, #[0,0,0,10,0,0,0]),(9, #[11,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,14,16,0,0,0,0]),(4, #[0,15,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [4129,8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
theorem s9_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s9_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8209,2320,1537,7,56,73,896,3200,12416,5376] 8225 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8209,2320,1537,7,56,73,896,3200,12416,5376] 8225 = false := by decide +kernel
    simp [err] at ha
theorem s9_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 5 [145,273,529,1041,2065,4113,8209] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s9_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep9
