import F2435Rep16C22
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p110 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,13]),(10, #[3,0,0,0,7,0,11]),(12, #[0,0,4,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,6,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,8,0,0,0,0,0]),(12, #[0,0,9,0,0,0,10]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,12,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[14,0,0,0,17,0,0]),(12, #[0,0,15,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,18,0,0,0,0,0]),(12, #[0,0,19,20,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [8449,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
def p111 : FanoMRV.Plan := #[(13, #[0,0,0,2,0,0,4]),(16, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [8464,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
def p112 : FanoMRV.Plan := #[(12, #[0,0,0,2,0,0,4]),(15, #[0,0,0,0,0,0,3]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [8480,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
theorem s16_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s16_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p113 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,4,0,0,0,0,0]),(5, #[0,5,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
def p114 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,6,10]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(4, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(3, #[12,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep16
