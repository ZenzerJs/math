import F2435Rep14C22
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [8288,4640,2305,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8288,4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
theorem s14_104 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · exact s14_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · exact s14_107 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s14_91 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_92 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_99 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s14_100 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p110 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,9,15]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(4, #[5,0,0,8,0,0,0]),(15, #[6,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[10,0,0,0,0,12,0]),(4, #[0,0,0,11,0,0,0]),(16, #[0,0,0,0,0,0,0]),(2, #[13,0,0,0,0,0,0]),(3, #[14,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(2, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
def p111 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,7,0]),(10, #[0,0,0,0,0,0,3]),(14, #[0,4,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
end ShanDenseSearch.Fano2435.Rep14
