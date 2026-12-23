import F2435Rep12C21
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_88 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_89 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4624,2305,1544,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,2305,1544,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,2305,1544,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,2305,1544,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · exact s12_90 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4624,2305,1544,7,56,73,896,3200,12416,5376] 2128 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,2305,1544,7,56,73,896,3200,12416,5376] 2128 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4624,2305,1544,7,56,73,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4624,2305,1544,7,56,73,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [err] at ha
  · exact s12_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p95 : FanoMRV.Plan := #[(6, #[0,0,0,2,0,0,9]),(3, #[3,5,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(3, #[0,10,13,0,0,0,0]),(13, #[0,0,0,11,0,0,0]),(14, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,14,0,0,0]),(10, #[0,0,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0])]
theorem q95 : FanoMRV.check 4 (block ps) p95 18 0 [224,4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [224,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q95
def p97 : FanoMRV.Plan := #[(15, #[2,0,6,0,0,14,0]),(9, #[0,3,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,7,0,0,10,0,13]),(12, #[8,0,0,0,0,0,0]),(3, #[9,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,11,0,0]),(11, #[0,0,0,0,0,12,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,15,0,0,16,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q97 : FanoMRV.check 4 (block ps) p97 18 0 [161,1120,4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,1120,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q97
def p98 : FanoMRV.Plan := #[(15, #[2,0,6,0,0,8,0]),(4, #[0,0,0,0,3,0,0]),(3, #[0,4,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,7]),(11, #[0,0,0,0,0,0,0]),(9, #[0,9,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q98 : FanoMRV.check 4 (block ps) p98 18 0 [8225,1120,4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,1120,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q98
end ShanDenseSearch.Fano2435.Rep12
