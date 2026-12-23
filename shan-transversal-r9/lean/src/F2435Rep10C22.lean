import F2435Rep10C21
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 161 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 161 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · exact s10_90 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s10_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p93 : FanoMRV.Plan := #[(10, #[2,0,0,0,10,15,0]),(14, #[0,0,0,0,3,5,0]),(4, #[0,0,0,0,0,4,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,6,7,0]),(15, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,8,0]),(8, #[0,0,9,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(14, #[11,0,0,0,0,13,0]),(4, #[0,0,0,0,0,12,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,14,0]),(12, #[0,0,0,0,0,0,0]),(14, #[16,0,0,0,20,0,0]),(12, #[0,0,17,0,0,19,0]),(4, #[0,0,0,0,0,18,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,21,0]),(8, #[0,0,0,0,0,0,0])]
theorem q93 : FanoMRV.check 4 (block ps) p93 18 0 [161,1041,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,1041,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q93
def p94 : FanoMRV.Plan := #[(10, #[2,0,0,0,7,10,0]),(12, #[3,0,0,0,0,0,0]),(4, #[0,0,0,0,4,0,0]),(9, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,6,0]),(11, #[0,0,0,0,0,0,0]),(11, #[0,0,0,0,8,0,0]),(12, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,0])]
theorem q94 : FanoMRV.check 4 (block ps) p94 18 0 [8225,1041,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_94 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,1041,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q94
end ShanDenseSearch.Fano2435.Rep10
