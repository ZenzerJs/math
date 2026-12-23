import F2435Rep11C32
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p142 : FanoMRV.Plan := #[(3, #[0,2,0,6,0,0,0]),(12, #[3,0,0,5,0,0,0]),(13, #[0,0,0,4,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(7, #[7,0,0,0,13,0,0]),(12, #[8,0,11,12,0,0,0]),(9, #[0,9,0,0,0,0,0]),(15, #[0,0,0,10,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[14,0,17,18,0,0,0]),(16, #[15,0,0,0,0,0,0]),(8, #[0,16,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,19,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q142 : FanoMRV.check 4 (block ps) p142 18 0 [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_142 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q142
def p143 : FanoMRV.Plan := #[(3, #[2,0,0,0,5,0,0]),(9, #[0,0,0,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q143 : FanoMRV.check 4 (block ps) p143 18 0 [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_143 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q143
def p144 : FanoMRV.Plan := #[(3, #[2,0,0,0,0,5,0]),(8, #[0,0,0,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q144 : FanoMRV.check 4 (block ps) p144 18 0 [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_144 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q144
theorem s11_140 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_141 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_142 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4612 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s11_143 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_144 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4108,2308,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p146 : FanoMRV.Plan := #[(3, #[2,8,0,0,11,15,0]),(14, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,4,5,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(2, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,9,0,0,0,0,0]),(8, #[0,0,0,0,10,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[12,0,0,14,0,0,0]),(8, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[16,0,0,18,0,0,0]),(9, #[0,0,0,0,0,17,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q146 : FanoMRV.check 4 (block ps) p146 18 0 [138,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_146 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q146
def p147 : FanoMRV.Plan := #[(3, #[2,0,0,0,4,10,0]),(2, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[5,0,0,8,0,0,0]),(2, #[6,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(8, #[0,0,0,0,0,0,0]),(12, #[11,0,0,14,0,0,0]),(2, #[12,0,0,0,0,13,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0])]
theorem q147 : FanoMRV.check 4 (block ps) p147 18 0 [266,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep11
