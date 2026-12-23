import F2435Rep9C21
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 4 [8449,8450,8452,8456,8464,8480,8512] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8449 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8449 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8450 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8450 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8452 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8452 = false := by decide +kernel
    simp [err] at ha
  · exact s9_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4609,2305,1544,7,56,73,896,3200,12416,5376] 8512 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4609,2305,1544,7,56,73,896,3200,12416,5376] 8512 = false := by decide +kernel
    simp [err] at ha
def p98 : FanoMRV.Plan := #[(4, #[0,2,0,3,0,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,4,14,0]),(7, #[5,0,0,0,8,0,0]),(11, #[0,0,0,0,0,6,0]),(5, #[0,0,0,0,0,7,0]),(6, #[0,0,0,0,0,0,0]),(11, #[9,0,0,0,0,11,0]),(15, #[10,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,12,13,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(7, #[15,0,0,0,19,0,0]),(11, #[0,0,0,0,16,0,0]),(3, #[0,0,0,0,17,18,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(11, #[20,0,0,0,0,0,0]),(15, #[21,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q98 : FanoMRV.check 4 (block ps) p98 18 0 [4610,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q98
def p99 : FanoMRV.Plan := #[(4, #[0,0,2,3,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,4,14,0]),(11, #[5,0,0,0,8,0,0]),(7, #[0,0,0,0,0,6,0]),(5, #[0,0,0,0,0,7,0]),(6, #[0,0,0,0,0,0,0]),(7, #[9,0,0,0,0,11,0]),(15, #[10,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,12,13,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(11, #[15,0,0,0,19,0,0]),(7, #[0,0,0,0,16,0,0]),(3, #[0,0,0,0,17,18,0]),(16, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(7, #[20,0,0,0,0,0,0]),(15, #[21,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q99 : FanoMRV.check 4 (block ps) p99 18 0 [4612,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q99
def p100 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,0,0]),(16, #[0,0,0,3,0,0,0]),(15, #[4,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q100 : FanoMRV.check 4 (block ps) p100 18 0 [4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_100 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q100
def p101 : FanoMRV.Plan := #[(4, #[0,0,0,0,0,2,0]),(15, #[0,0,0,3,0,0,0]),(16, #[4,0,0,0,0,0,0]),(8, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q101 : FanoMRV.check 4 (block ps) p101 18 0 [4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_101 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q101
end ShanDenseSearch.Fano2435.Rep9
