import F2435Rep15C16
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8705,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
def p79 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,0,2]),(12, #[0,0,3,4,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [8706,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8706,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
def p80 : FanoMRV.Plan := #[(10, #[0,0,0,0,0,0,2]),(8, #[0,0,3,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q80 : FanoMRV.check 4 (block ps) p80 18 0 [8708,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_80 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8708,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q80
def p82 : FanoMRV.Plan := #[(5, #[0,0,0,2,0,5,0]),(9, #[0,0,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,6,7,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [208,8720,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,8720,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,0,4]),(9, #[0,0,0,0,0,0,3]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,5,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [1104,8720,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1104,8720,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
def p84 : FanoMRV.Plan := #[(5, #[2,0,0,6,0,0,0]),(9, #[0,0,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,7,8,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [4176,8720,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,8720,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
theorem s15_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8720,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8720,2305,1544,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8720,2305,1544,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8720,2305,1544,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8720,2305,1544,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · exact s15_83 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8720,2305,1544,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8720,2305,1544,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · exact s15_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8720,2305,1544,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8720,2305,1544,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep15
