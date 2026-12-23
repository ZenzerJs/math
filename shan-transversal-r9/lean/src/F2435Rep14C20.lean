import F2435Rep14C19
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_93 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s14_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s14_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p96 : FanoMRV.Plan := #[(6, #[2,0,0,0,0,0,14]),(10, #[3,0,0,0,7,12,0]),(14, #[0,0,0,0,4,6,0]),(3, #[0,0,0,0,0,5,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(14, #[8,0,0,0,0,10,0]),(3, #[0,0,0,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,11,0]),(11, #[0,0,0,0,0,0,0]),(4, #[0,13,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,15,16,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q96 : FanoMRV.check 4 (block ps) p96 18 0 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q96
def p97 : FanoMRV.Plan := #[(6, #[2,0,0,13,0,0,0]),(10, #[3,0,0,0,6,11,0]),(13, #[0,0,0,4,0,0,0]),(3, #[0,5,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,9,0]),(3, #[0,0,0,0,0,8,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,10,0]),(11, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,14,15,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q97 : FanoMRV.check 4 (block ps) p97 18 0 [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q97
end ShanDenseSearch.Fano2435.Rep14
