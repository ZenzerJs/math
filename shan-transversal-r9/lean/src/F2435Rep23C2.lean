import F2435Rep23C1
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q12 : FanoMRV.check 4 (block ps) p12 18 0 [2564,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_12 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q12
def p14 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(2, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(4, #[0,0,5,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(2, #[10,0,15,0,0,17,0]),(10, #[0,0,0,0,0,0,11]),(14, #[0,0,0,12,0,0,0]),(4, #[0,0,13,0,0,0,0]),(3, #[0,0,0,0,0,14,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,18]),(13, #[0,0,0,0,0,0,0])]
theorem q14 : FanoMRV.check 4 (block ps) p14 18 0 [592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q14
def p15 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(2, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(4, #[0,0,5,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(2, #[10,0,13,0,0,0,0]),(3, #[0,0,11,0,0,0,0]),(10, #[0,0,0,0,0,0,12]),(7, #[0,0,0,0,0,0,0]),(3, #[14,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0])]
theorem q15 : FanoMRV.check 4 (block ps) p15 18 0 [2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_15 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q15
def p16 : FanoMRV.Plan := #[(16, #[0,0,2,0,12,0,0]),(2, #[3,0,8,0,10,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,5,0,0,0]),(4, #[0,0,6,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(2, #[13,0,16,0,0,0,0]),(3, #[0,0,14,0,0,0,0]),(10, #[0,0,0,0,0,0,15]),(7, #[0,0,0,0,0,0,0]),(3, #[17,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,18]),(8, #[0,0,0,0,0,0,0])]
theorem q16 : FanoMRV.check 4 (block ps) p16 18 0 [4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q16
theorem s23_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s23_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s23_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p17 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q17 : FanoMRV.check 4 (block ps) p17 18 0 [2576,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q17
end ShanDenseSearch.Fano2435.Rep23
