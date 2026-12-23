import F2435Rep13C21
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_93 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · exact s13_94 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · exact s13_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s13_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_86 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s13_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p98 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,12]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,8,0,0,0]),(15, #[6,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,11,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,13]),(2, #[0,0,0,0,0,0,0])]
theorem q98 : FanoMRV.check 4 (block ps) p98 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_98 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q98
def p99 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,7,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0])]
theorem q99 : FanoMRV.check 4 (block ps) p99 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_99 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q99
def p100 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,6,10]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[7,0,0,0,0,0,0]),(3, #[8,0,0,0,0,0,0]),(4, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(2, #[12,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q100 : FanoMRV.check 4 (block ps) p100 18 0 [4108,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_100 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q100
end ShanDenseSearch.Fano2435.Rep13
