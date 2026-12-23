import F2435Rep7C20
namespace ShanDenseSearch.Fano2435.Rep7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p102 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(15, #[0,0,0,0,0,3,0]),(3, #[0,0,0,0,4,0,0]),(10, #[5,7,0,0,0,0,0]),(14, #[0,6,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q102 : FanoMRV.check 4 (block ps) p102 18 0 [2568,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q102
def p103 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [2576,161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
theorem s7_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s7_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p104 : FanoMRV.Plan := #[(2, #[0,2,4,6,16,0,0]),(13, #[0,0,0,0,3,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,7,0,0]),(15, #[0,0,0,0,0,8,0]),(9, #[9,11,0,0,0,0,14]),(4, #[0,10,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[12,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,13]),(10, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,15,0]),(5, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,17,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(2, #[0,2,6,10,17,0,0]),(13, #[0,0,0,0,3,4,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,8,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,11,14,0]),(15, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,18,19,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,20,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
end ShanDenseSearch.Fano2435.Rep7
