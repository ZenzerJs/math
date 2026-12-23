import F2435Rep11C27
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p115 : FanoMRV.Plan := #[(3, #[0,0,2,3,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,4,14,0]),(11, #[5,0,0,0,8,0,0]),(7, #[0,0,0,0,0,6,0]),(5, #[0,0,0,0,0,7,0]),(6, #[0,0,0,0,0,0,0]),(7, #[9,0,0,0,0,11,0]),(15, #[10,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,12,13,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(11, #[15,0,0,0,19,0,0]),(7, #[0,0,0,0,16,0,0]),(4, #[0,0,0,0,17,18,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(7, #[20,0,0,0,0,0,0]),(15, #[21,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q115 : FanoMRV.check 4 (block ps) p115 18 0 [4612,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_115 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q115
def p116 : FanoMRV.Plan := #[(3, #[0,0,0,0,2,0,0]),(16, #[0,0,0,3,0,0,0]),(15, #[4,0,0,0,0,0,0]),(9, #[5,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q116 : FanoMRV.check 4 (block ps) p116 18 0 [4624,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_116 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q116
def p117 : FanoMRV.Plan := #[(3, #[0,0,0,0,0,2,0]),(15, #[0,0,0,3,0,0,0]),(16, #[4,0,0,0,0,0,0]),(8, #[5,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q117 : FanoMRV.check 4 (block ps) p117 18 0 [4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_117 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q117
theorem s11_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_114 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_115 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s11_116 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_117 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p120 : FanoMRV.Plan := #[(3, #[2,0,0,0,10,14,0]),(10, #[0,0,0,3,0,0,9]),(14, #[4,0,0,0,7,0,8]),(2, #[0,0,0,0,5,6,0]),(6, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,11,0,0,13]),(16, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,15,0,0,17]),(15, #[0,0,0,0,0,0,16]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0])]
theorem q120 : FanoMRV.check 4 (block ps) p120 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q120
def p121 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,7,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0])]
theorem q121 : FanoMRV.check 4 (block ps) p121 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_121 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q121
end ShanDenseSearch.Fano2435.Rep11
