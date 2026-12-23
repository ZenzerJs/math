import F2435Rep0C11
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s0_58 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q58
def p59 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q59 : FanoMRV.check 4 (block ps) p59 18 0 [2592,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_59 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q59
theorem s0_55 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s0_56 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_57 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s0_58 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_59 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p62 : FanoMRV.Plan := #[(10, #[0,0,2,0,0,8,0]),(14, #[0,0,0,0,0,3,0]),(3, #[0,0,0,0,4,6,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,9,0,0]),(8, #[0,0,10,11,0,0,14]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,0,0,0]),(5, #[13,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q62 : FanoMRV.check 4 (block ps) p62 18 0 [2561,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_62 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q62
def p63 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q63 : FanoMRV.check 4 (block ps) p63 18 0 [2564,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [2576,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
def p65 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q65 : FanoMRV.check 4 (block ps) p65 18 0 [2592,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_65 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q65
end ShanDenseSearch.Fano2435.Rep0
