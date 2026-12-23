import F2435Rep15C6
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8450,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,6]),(8, #[3,0,0,0,0,0,5]),(12, #[0,0,0,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [8452,289,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8452,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
def p37 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,0,5]),(4, #[0,0,0,0,0,3,0]),(9, #[4,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0])]
theorem q37 : FanoMRV.check 4 (block ps) p37 18 0 [208,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q37
def p38 : FanoMRV.Plan := #[(16, #[2,0,0,0,5,0,9]),(10, #[0,0,0,0,0,3,4]),(12, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,6,0]),(8, #[0,0,7,0,0,0,8]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [1104,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1104,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
def p39 : FanoMRV.Plan := #[(16, #[2,0,0,0,7,0,0]),(10, #[0,0,0,3,0,5,0]),(14, #[0,0,0,0,0,4,0]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(7, #[9,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [8272,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8272,8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
theorem s15_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · exact s15_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8456,289,4113,2320,1537,7,56,73,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [err] at ha
  · exact s15_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep15
