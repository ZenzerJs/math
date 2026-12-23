import F2435Rep23C0
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s23_4 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s23_5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s23_6 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_7 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p8 : FanoMRV.Plan := #[(9, #[0,0,2,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q8 : FanoMRV.check 4 (block ps) p8 18 0 [2576,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_8 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q8
def p9 : FanoMRV.Plan := #[(8, #[0,0,2,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q9 : FanoMRV.check 4 (block ps) p9 18 0 [2592,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_9 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q9
theorem s23_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s23_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_8 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_9 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p11 : FanoMRV.Plan := #[(10, #[0,0,0,0,2,11,0]),(14, #[0,0,0,0,0,3,0]),(2, #[0,0,0,4,7,9,0]),(3, #[0,0,0,0,5,6,0]),(7, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,10]),(13, #[0,0,0,0,0,0,0]),(14, #[0,0,12,0,0,0,0]),(2, #[0,0,0,13,16,18,0]),(3, #[0,0,0,0,14,15,0]),(15, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,17]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,19]),(13, #[0,0,0,0,0,0,0])]
theorem q11 : FanoMRV.check 4 (block ps) p11 18 0 [2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_11 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q11
def p12 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep23
