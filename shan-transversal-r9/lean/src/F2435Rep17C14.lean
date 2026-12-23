import F2435Rep17C13
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s17_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q60
def p61 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q61 : FanoMRV.check 4 (block ps) p61 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q61
theorem s17_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s17_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s17_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p64 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,10,0]),(4, #[0,0,0,3,0,8,0]),(15, #[0,0,0,0,0,0,4]),(2, #[0,0,5,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(3, #[0,7,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,11,0,15,0]),(4, #[0,0,12,0,0,14,0]),(8, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,16,17,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,10,0]),(4, #[0,0,0,3,0,8,0]),(15, #[0,0,0,0,0,0,4]),(2, #[0,5,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(3, #[0,0,7,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,11,0,15,0]),(15, #[0,0,0,0,0,0,12]),(2, #[0,13,0,0,0,0,0]),(5, #[0,0,0,0,0,14,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p66 : FanoMRV.Plan := #[(14, #[0,0,2,0,10,0,0]),(2, #[0,0,0,3,0,7,0]),(4, #[0,4,0,0,0,6,0]),(12, #[0,0,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,8,0,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,11,0,15,0]),(15, #[0,0,0,0,0,0,12]),(2, #[0,0,13,0,0,0,0]),(5, #[0,0,0,0,0,14,0]),(3, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
end ShanDenseSearch.Fano2435.Rep17
