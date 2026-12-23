import F2435Rep12C27
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q120 : FanoMRV.check 4 (block ps) p120 18 0 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q120
def p121 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(12, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q121 : FanoMRV.check 4 (block ps) p121 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_121 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q121
def p122 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q122 : FanoMRV.check 4 (block ps) p122 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_122 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q122
theorem s12_118 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_119 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_120 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s12_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_122 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p123 : FanoMRV.Plan := #[(3, #[2,14,0,0,18,20,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,0,4,9,0,0,0]),(4, #[0,0,0,0,5,7,0]),(2, #[0,0,0,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,8,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,12,0]),(2, #[0,0,0,0,11,0,0]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,13,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,15,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,17,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,19]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,21]),(13, #[0,0,0,0,0,0,0])]
theorem q123 : FanoMRV.check 4 (block ps) p123 18 0 [8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_123 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q123
end ShanDenseSearch.Fano2435.Rep12
