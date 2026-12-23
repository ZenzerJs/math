import F2435Rep4C12
namespace ShanDenseSearch.Fano2435.Rep4
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p62 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,8,0]),(10, #[0,0,0,0,0,3,0]),(3, #[0,0,0,0,4,6,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(12, #[0,0,10,11,0,0,14]),(9, #[0,0,0,0,0,0,0]),(9, #[12,0,0,0,0,0,0]),(4, #[0,0,0,13,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [2561,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
def p63 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [2562,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(13, #[0,0,2,0,0,3,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [2576,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2592,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
theorem s4_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s4_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s4_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s4_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s4_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2308,1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2308,1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p66 : FanoMRV.Plan := #[(2, #[2,9,0,0,11,13,0]),(14, #[0,0,3,0,0,0,0]),(10, #[0,0,0,0,0,4,0]),(3, #[0,0,0,0,5,7,0]),(9, #[0,0,0,0,6,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,8,0,0]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,10,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,14,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s4_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
end ShanDenseSearch.Fano2435.Rep4
