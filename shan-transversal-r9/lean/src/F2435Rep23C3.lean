import F2435Rep23C2
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p18 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q18 : FanoMRV.check 4 (block ps) p18 18 0 [2592,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q18
theorem s23_10 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s23_11 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s23_12 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p20 : FanoMRV.Plan := #[(10, #[0,0,2,0,0,13,0]),(14, #[0,0,0,0,0,3,0]),(2, #[0,0,0,4,9,11,0]),(4, #[0,0,0,0,5,7,0]),(3, #[0,0,0,0,0,6,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,12]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,14,0,0]),(2, #[0,0,0,15,18,20,0]),(3, #[0,0,0,0,16,17,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,21]),(9, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
def p21 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [2562,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
def p23 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(2, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(4, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(2, #[10,15,0,0,0,17,0]),(14, #[0,0,0,0,0,0,11]),(10, #[0,0,0,12,0,0,0]),(4, #[0,13,0,0,0,0,0]),(3, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(9, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
def p24 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(2, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(4, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(2, #[10,13,0,0,0,0,0]),(3, #[0,11,0,0,0,0,0]),(14, #[0,0,0,0,0,0,12]),(11, #[0,0,0,0,0,0,0]),(3, #[14,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
end ShanDenseSearch.Fano2435.Rep23
