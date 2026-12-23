import F2435Rep9C22
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_91 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s9_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p104 : FanoMRV.Plan := #[(4, #[2,0,0,0,10,14,0]),(10, #[0,0,0,3,0,0,9]),(14, #[4,0,0,0,7,0,8]),(3, #[0,0,0,5,0,0,0]),(8, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q104 : FanoMRV.check 4 (block ps) p104 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q104
def p105 : FanoMRV.Plan := #[(3, #[2,0,0,0,11,15,0]),(10, #[0,0,3,0,0,5,0]),(5, #[0,0,4,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[6,8,0,0,0,0,0]),(4, #[0,0,0,7,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,9,10,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,12,0,0,13,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,14,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,16,0,0,17,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,18,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q105 : FanoMRV.check 4 (block ps) p105 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_105 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q105
def p106 : FanoMRV.Plan := #[(3, #[2,0,0,0,10,14,0]),(10, #[0,0,3,0,0,5,0]),(4, #[0,0,0,4,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,6,8,0]),(4, #[0,0,0,0,7,0,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,9,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,11,0,0,12,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,13,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,15,0,0,16,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,17,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
theorem q106 : FanoMRV.check 4 (block ps) p106 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q106
def p107 : FanoMRV.Plan := #[(4, #[2,0,0,0,10,14,0]),(10, #[0,0,0,3,0,0,9]),(3, #[0,0,0,4,0,0,0]),(14, #[5,7,0,0,8,0,0]),(8, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [8204,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
end ShanDenseSearch.Fano2435.Rep9
