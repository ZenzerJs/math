import F2435Rep19C13
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s19_44 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s19_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p64 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(3, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(2, #[0,0,5,0,0,0,0]),(4, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,10,0,14,0]),(3, #[0,0,11,0,0,13,0]),(8, #[0,0,0,0,0,0,12]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,15,16,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,9,0]),(3, #[0,0,0,3,0,7,0]),(15, #[0,0,0,0,0,0,4]),(2, #[0,5,0,0,0,0,0]),(4, #[0,0,0,0,0,6,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,10,0,15,0]),(15, #[0,0,0,0,0,0,11]),(2, #[0,12,0,0,0,0,0]),(5, #[0,0,0,0,0,13,0]),(8, #[14,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2114,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
def p66 : FanoMRV.Plan := #[(14, #[0,0,2,0,10,0,0]),(2, #[0,0,0,3,0,7,0]),(3, #[0,4,0,0,0,6,0]),(12, #[0,0,0,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,8,0,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,11,0,16,0]),(15, #[0,0,0,0,0,0,12]),(2, #[0,0,13,0,0,0,0]),(5, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4162,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
end ShanDenseSearch.Fano2435.Rep19
