import F2435Rep8C17
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s8_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s8_47 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_52 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_60 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_68 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2320 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2320 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1544,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1544,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p81 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,19,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,8,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,11,17,0]),(16, #[0,0,0,0,0,12,0]),(10, #[13,15,0,0,0,0,0]),(14, #[0,14,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(14, #[16,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(16, #[0,0,18,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,20,21,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,22,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q81 : FanoMRV.check 4 (block ps) p81 18 0 [145,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q81
def p82 : FanoMRV.Plan := #[(2, #[0,2,4,6,0,15,0]),(12, #[0,0,0,0,3,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,5,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,7,0,0]),(16, #[0,0,0,0,0,8,0]),(8, #[9,11,0,0,0,0,13]),(4, #[0,10,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(3, #[0,12,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,0,14,0]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,16,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
def p83 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,17,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,7,8,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,11,14,0]),(16, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,15,0,0,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,20,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q83 : FanoMRV.check 4 (block ps) p83 18 0 [8209,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q83
end ShanDenseSearch.Fano2435.Rep8
