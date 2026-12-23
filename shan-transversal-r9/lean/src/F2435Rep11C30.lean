import F2435Rep11C29
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q127 : FanoMRV.check 4 (block ps) p127 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
def p128 : FanoMRV.Plan := #[(3, #[2,0,0,0,0,5,0]),(12, #[0,0,0,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q128 : FanoMRV.check 4 (block ps) p128 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_128 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q128
theorem s11_124 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_125 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s11_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s11_127 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_128 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p130 : FanoMRV.Plan := #[(3, #[2,0,8,0,11,15,0]),(10, #[3,0,0,6,0,0,0]),(4, #[0,0,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(2, #[7,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,9,0,0,0,0]),(12, #[0,0,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[12,0,0,14,0,0,0]),(12, #[0,0,0,0,0,13,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[16,0,0,18,0,0,0]),(13, #[0,0,0,0,0,17,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q130 : FanoMRV.check 4 (block ps) p130 18 0 [140,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_130 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q130
def p131 : FanoMRV.Plan := #[(3, #[2,0,0,0,4,10,0]),(2, #[3,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[5,0,0,8,0,0,0]),(2, #[6,0,0,0,7,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(12, #[0,0,0,0,0,0,0]),(8, #[11,0,0,14,0,0,0]),(2, #[12,0,0,0,0,13,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q131 : FanoMRV.check 4 (block ps) p131 18 0 [268,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_131 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q131
def p132 : FanoMRV.Plan := #[(4, #[2,0,0,0,3,4,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q132 : FanoMRV.check 4 (block ps) p132 18 0 [2060,8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_132 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q132
end ShanDenseSearch.Fano2435.Rep11
