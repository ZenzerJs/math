import F2435Rep12C24
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_101 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s12_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s12_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p107 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,3,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,4,8,0]),(3, #[0,0,5,0,0,7,0]),(5, #[0,0,0,0,6,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,9,0,11,0,0]),(5, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
def p108 : FanoMRV.Plan := #[(4, #[0,2,6,0,0,0,0]),(8, #[3,0,5,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[7,0,10,11,0,0,0]),(9, #[0,0,8,9,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,0,0,0]),(9, #[0,0,13,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q108 : FanoMRV.check 4 (block ps) p108 18 0 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q108
def p109 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(8, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q109 : FanoMRV.check 4 (block ps) p109 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q109
def p110 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
end ShanDenseSearch.Fano2435.Rep12
