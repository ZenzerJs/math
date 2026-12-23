import F2435Rep22C7
namespace ShanDenseSearch.Fano2435.Rep22
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s22_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
def p44 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q44 : FanoMRV.check 4 (block ps) p44 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_44 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q44
theorem s22_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s22_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s22_43 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p47 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(3, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(4, #[0,0,0,0,0,5,0]),(16, #[0,0,0,6,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,10,12,0,17,0]),(8, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,13]),(16, #[0,0,0,14,0,0,0]),(4, #[0,0,0,0,0,15,0]),(2, #[0,16,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(15, #[0,0,0,0,0,0,0])]
theorem q47 : FanoMRV.check 4 (block ps) p47 18 0 [578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q47
def p48 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(3, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(4, #[0,0,0,0,0,5,0]),(16, #[0,0,0,6,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,10,0,13,0]),(15, #[0,0,0,0,0,0,11]),(5, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0])]
theorem q48 : FanoMRV.check 4 (block ps) p48 18 0 [2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_48 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q48
def p49 : FanoMRV.Plan := #[(14, #[0,0,2,0,12,0,0]),(3, #[0,3,0,5,0,10,0]),(12, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,6]),(16, #[0,0,0,7,0,0,0]),(4, #[0,0,0,0,0,8,0]),(2, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,11]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,13,0,16,0]),(15, #[0,0,0,0,0,0,14]),(5, #[0,0,0,0,0,15,0]),(2, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,0])]
theorem q49 : FanoMRV.check 4 (block ps) p49 18 0 [4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
end ShanDenseSearch.Fano2435.Rep22
