import F2435Rep8C7
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p38 : FanoMRV.Plan := #[(2, #[2,0,11,0,13,15,0]),(10, #[0,0,0,0,3,0,0]),(14, #[0,0,0,0,0,4,0]),(8, #[5,7,0,0,0,0,9]),(4, #[0,0,0,0,6,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,8,0,0]),(13, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,10,0]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,12,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,14,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [4106,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
def p39 : FanoMRV.Plan := #[(2, #[2,0,9,0,13,17,0]),(10, #[0,0,0,0,3,6,0]),(14, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,10,11,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,12,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,14,15,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,16,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,18,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [8202,2312,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
theorem s8_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s8_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2312,1538,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1538,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s8_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep8
