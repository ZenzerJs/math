import F2435Rep14C26
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
def p128 : FanoMRV.Plan := #[(3, #[0,2,10,0,0,0,0]),(12, #[3,0,6,7,0,0,0]),(13, #[0,0,4,5,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(13, #[0,0,9,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[11,0,13,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q128 : FanoMRV.check 4 (block ps) p128 18 0 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_128 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q128
def p129 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(15, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q129 : FanoMRV.check 4 (block ps) p129 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q129
def p130 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(16, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q130 : FanoMRV.check 4 (block ps) p130 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_130 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q130
theorem s14_126 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_127 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_128 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s14_129 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_130 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p131 : FanoMRV.Plan := #[(3, #[2,7,0,0,17,20,0]),(10, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,5,6,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[0,8,12,0,0,0,0]),(4, #[9,0,0,0,10,11,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[13,0,0,15,0,0,0]),(13, #[0,0,0,14,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[16,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,18,0,0,0,0,19]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,21,0,0,0,0,22]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q131 : FanoMRV.check 4 (block ps) p131 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_131 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q131
end ShanDenseSearch.Fano2435.Rep14
