import F2435Rep15C23
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8456 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8456 = false := by decide +kernel
    simp [err] at ha
  · exact s15_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_112 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [266,140,2308,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p113 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,7,13]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(16, #[0,0,0,5,0,0,0]),(6, #[0,0,0,0,6,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,12,0]),(4, #[0,0,9,0,0,0,0]),(3, #[10,0,0,0,0,0,0]),(16, #[0,0,11,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0])]
theorem q113 : FanoMRV.check 4 (block ps) p113 18 0 [2058,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_113 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q113
def p114 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,9,14]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(15, #[5,0,7,0,0,0,0]),(4, #[0,6,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,0,0]),(3, #[11,0,0,0,0,0,0]),(4, #[0,0,12,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,15]),(3, #[16,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [4106,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
def p115 : FanoMRV.Plan := #[(2, #[2,0,0,0,11,15,0]),(14, #[0,0,0,3,0,0,8]),(4, #[0,0,0,0,4,6,0]),(9, #[0,5,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,9,10,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,12,0,0,14]),(16, #[0,0,0,0,0,0,13]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,16,0,0,18]),(15, #[0,0,0,0,0,0,17]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [8202,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
end ShanDenseSearch.Fano2435.Rep15
