import F2435Rep5C16
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p77 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [2592,145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
theorem s5_73 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s5_74 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 2576 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 2576 = false := by decide +kernel
    simp [err] at ha
  · exact s5_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,2305,1552,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,2305,1552,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p78 : FanoMRV.Plan := #[(2, #[0,2,4,6,0,17,0]),(12, #[0,0,0,0,3,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,7,0,0]),(16, #[0,0,0,0,0,8,0]),(8, #[9,13,0,0,0,0,15]),(12, #[0,10,0,0,0,0,11]),(4, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,12,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,14,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,16,0]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
def p79 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,17,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,8,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,11,14,0]),(16, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,15,0,0,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,20,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
end ShanDenseSearch.Fano2435.Rep5
