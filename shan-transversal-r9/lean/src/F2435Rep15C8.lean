import F2435Rep15C7
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · exact s15_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8464 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8464 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8480 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8480 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [289,4113,2320,1537,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p40 : FanoMRV.Plan := #[(8, #[2,0,5,6,0,0,10]),(3, #[0,3,0,0,4,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(14, #[0,0,0,8,0,0,0]),(11, #[0,0,0,0,9,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(14, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [2081,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2081,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
def p41 : FanoMRV.Plan := #[(2, #[0,2,5,8,0,0,0]),(14, #[0,0,0,3,0,0,4]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[0,0,0,6,0,0,7]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[9,0,0,12,0,0,19]),(16, #[0,10,0,0,11,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,13,16,0,0,0,0]),(13, #[0,14,0,0,0,0,0]),(3, #[0,0,15,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,17,0,0,0,0,0]),(3, #[0,18,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,20,21,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [8225,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
theorem s15_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · exact s15_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4113,2320,1537,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4113,2320,1537,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s15_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep15
