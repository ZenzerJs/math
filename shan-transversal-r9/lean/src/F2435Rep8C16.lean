import F2435Rep8C15
namespace ShanDenseSearch.Fano2435.Rep8
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p77 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,15]),(2, #[3,7,10,0,0,0,0]),(3, #[0,4,6,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(3, #[8,0,9,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[11,13,0,0,0,0,0]),(4, #[0,12,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[14,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,16,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
def p78 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s8_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
theorem s8_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s8_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [224,4176,2312,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s8_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s8_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep8
