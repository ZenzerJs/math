import F2435Rep10C25
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · exact s10_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4640,2305,1544,7,56,73,896,3200,12416,5376] 4192 = false := by decide +kernel
    simp [err] at ha
  · exact s10_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
theorem s10_87 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_96 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s10_98 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s10_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p108 : FanoMRV.Plan := #[(8, #[0,0,2,3,0,13,16]),(13, #[0,0,0,0,0,0,0]),(13, #[4,0,0,0,0,0,0]),(15, #[5,0,11,0,0,0,0]),(4, #[6,0,8,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(6, #[0,9,0,0,0,0,0]),(3, #[10,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,12,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[14,0,0,0,0,15,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q108 : FanoMRV.check 4 (block ps) p108 18 0 [268,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_108 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [268,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q108
def p109 : FanoMRV.Plan := #[(3, #[2,0,0,0,8,12,0]),(10, #[0,0,3,0,0,5,0]),(5, #[0,0,4,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[6,7,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,9,0,0,10,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,11,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,13,0,0,14,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q109 : FanoMRV.check 4 (block ps) p109 18 0 [2060,138,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_109 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2060,138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q109
end ShanDenseSearch.Fano2435.Rep10
