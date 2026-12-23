import F2435Rep0C16
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p85 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,20]),(2, #[3,10,13,0,0,0,0]),(3, #[0,0,4,0,0,7,0]),(4, #[0,0,0,0,0,5,0]),(14, #[0,0,0,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(9, #[0,0,0,0,9,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,11,0,12,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[14,0,0,0,0,17,0]),(4, #[0,0,0,0,0,15,0]),(14, #[0,0,0,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[18,0,0,0,0,0,0]),(9, #[0,0,0,0,19,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,21,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
def p86 : FanoMRV.Plan := #[(2, #[0,2,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q86 : FanoMRV.check 4 (block ps) p86 18 0 [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q86
theorem s0_83 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [224,4176,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s0_84 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s0_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
end ShanDenseSearch.Fano2435.Rep0
