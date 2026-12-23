import F2435Rep20C14
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_63 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q63
def p64 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,6,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,5,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q64 : FanoMRV.check 4 (block ps) p64 18 0 [2592,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_64 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q64
theorem s20_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s20_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s20_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p68 : FanoMRV.Plan := #[(2, #[0,0,2,9,0,14,0]),(4, #[0,0,0,3,6,7,0]),(16, #[0,0,0,0,0,0,4]),(3, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(9, #[0,0,0,0,0,0,0]),(15, #[10,0,0,0,0,12,0]),(4, #[0,0,0,0,11,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,13,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[15,0,0,0,0,18,0]),(15, #[0,0,0,0,0,16,0]),(4, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[19,0,0,0,0,0,0]),(9, #[20,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q68 : FanoMRV.check 4 (block ps) p68 18 0 [2116,578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_68 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q68
def p69 : FanoMRV.Plan := #[(2, #[0,0,0,2,0,11,0]),(16, #[3,0,0,7,0,0,0]),(15, #[0,0,0,0,4,0,0]),(4, #[0,0,0,0,0,5,0]),(3, #[0,0,6,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,8,0]),(15, #[0,0,0,0,9,0,0]),(3, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[12,0,0,0,14,0,0]),(15, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q69 : FanoMRV.check 4 (block ps) p69 18 0 [4164,578,2561,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_69 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4164,578,2561,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q69
end ShanDenseSearch.Fano2435.Rep20
