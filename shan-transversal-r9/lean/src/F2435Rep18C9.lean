import F2435Rep18C8
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s18_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s18_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s18_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1538,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1538,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p42 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,2,0]),(2, #[0,0,0,3,12,16,0]),(4, #[0,0,0,4,6,9,0]),(15, #[0,0,0,0,5,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(13, #[13,0,0,0,15,0,0]),(4, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[17,0,0,0,19,0,0]),(4, #[0,0,0,0,18,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [578,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p44 : FanoMRV.Plan := #[(2, #[0,0,0,2,7,15,0]),(3, #[0,0,0,0,3,5,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,6,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,8,0,14,0]),(13, #[9,0,0,0,0,12,0]),(16, #[0,0,10,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(8, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,0,0,16,22,0,0]),(12, #[17,0,0,0,0,20,0]),(15, #[0,0,18,0,0,0,0]),(4, #[0,0,0,0,19,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[21,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [2116,4162,2561,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,4162,2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
end ShanDenseSearch.Fano2435.Rep18
