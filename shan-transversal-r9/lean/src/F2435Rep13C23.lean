import F2435Rep13C22
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p101 : FanoMRV.Plan := #[(4, #[2,0,0,0,6,8,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,5,0,0]),(2, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0])]
theorem q101 : FanoMRV.check 4 (block ps) p101 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_101 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q101
theorem s13_97 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 140 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 140 = false := by decide +kernel
    simp [err] at ha
  · exact s13_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · exact s13_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p103 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,11,0]),(5, #[3,0,0,0,7,0,0]),(6, #[0,0,0,0,4,0,0]),(13, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(6, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(12, #[10,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[12,0,15,20,0,0,0]),(3, #[0,0,0,0,13,14,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,16,18,0]),(6, #[0,0,0,0,17,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,19,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,21,0,0,0]),(15, #[0,0,0,0,0,0,22]),(16, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
def p104 : FanoMRV.Plan := #[(8, #[2,0,5,6,0,0,0]),(9, #[0,0,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(9, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(8, #[4,0,0,0,0,0,0]),(15, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
def p106 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(16, #[0,0,0,5,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
end ShanDenseSearch.Fano2435.Rep13
