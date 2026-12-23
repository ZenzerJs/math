import F2435Rep12C23
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_80 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s12_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p102 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,13,16]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(15, #[5,0,11,0,0,0,0]),(3, #[6,0,8,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(6, #[0,9,0,0,0,0,0]),(12, #[0,0,0,0,0,10,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,12,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[14,0,0,0,0,15,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q102 : FanoMRV.check 4 (block ps) p102 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q102
def p103 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,7,13]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(16, #[0,0,0,5,0,0,0]),(6, #[0,0,0,0,6,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[8,0,0,0,0,12,0]),(4, #[0,9,0,0,0,0,0]),(3, #[10,0,0,0,0,0,0]),(16, #[0,0,11,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,14]),(16, #[0,0,0,0,0,0,0])]
theorem q103 : FanoMRV.check 4 (block ps) p103 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_103 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q103
def p104 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,13]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(15, #[5,0,7,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,0,0]),(3, #[11,0,0,0,0,0,0]),(2, #[0,0,0,0,0,12,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,14]),(2, #[15,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,14]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,0,0,7,0]),(3, #[0,0,0,0,0,6,0]),(15, #[0,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(3, #[11,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(3, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
end ShanDenseSearch.Fano2435.Rep12
