import F2435Rep12C18
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s12_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [145,4609,2305,1544,7,56,73,896,3200,12416,5376] 4129 = false := by decide +kernel
    simp [err] at ha
  · exact s12_83 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p84 : FanoMRV.Plan := #[(6, #[2,0,0,0,0,0,18]),(10, #[3,0,0,0,8,13,0]),(14, #[0,0,0,0,4,6,0]),(4, #[0,0,0,0,0,5,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,7,0]),(8, #[0,0,0,0,0,0,0]),(14, #[9,0,0,0,0,11,0]),(4, #[0,0,0,0,0,10,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,12,0]),(3, #[0,0,0,0,0,0,0]),(14, #[14,0,0,0,16,0,0]),(4, #[0,0,0,0,0,15,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,17,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,19,20,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q84 : FanoMRV.check 4 (block ps) p84 18 0 [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_84 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1041,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q84
def p85 : FanoMRV.Plan := #[(6, #[2,0,0,13,0,0,0]),(10, #[3,0,0,0,6,11,0]),(13, #[0,0,0,4,0,0,0]),(4, #[0,5,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,9,0]),(3, #[0,0,0,0,0,8,0]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,10,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,12,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,14,15,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q85 : FanoMRV.check 4 (block ps) p85 18 0 [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_85 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q85
end ShanDenseSearch.Fano2435.Rep12
