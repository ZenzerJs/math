import F2435Rep23C5
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p34 : FanoMRV.Plan := #[(8, #[0,0,2,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,5,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [2564,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,6,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,7,0,8,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [2576,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
def p36 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
theorem s23_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s23_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s23_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p39 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(2, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(4, #[0,0,0,0,0,5,0]),(16, #[0,0,0,6,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,10,12,0,17,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,13]),(16, #[0,0,0,14,0,0,0]),(4, #[0,0,0,0,0,15,0]),(3, #[0,0,16,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(15, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(2, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(4, #[0,0,0,0,0,5,0]),(16, #[0,0,0,6,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,10,0,13,0]),(3, #[0,0,0,0,0,11,0]),(15, #[0,0,0,0,0,0,12]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
end ShanDenseSearch.Fano2435.Rep23
