import F2435Rep12C25
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_106 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_107 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s12_108 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s12_109 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_110 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p111 : FanoMRV.Plan := #[(3, #[2,0,14,0,18,20,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,0,4,9,0,0,0]),(4, #[0,0,0,0,5,7,0]),(2, #[0,0,0,0,6,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,8,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,12,0]),(2, #[0,0,0,0,11,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,13,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,15,16,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,17,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,21]),(9, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
theorem s12_100 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_101 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s12_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_111 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p114 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,13,16]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(15, #[5,0,11,0,0,0,0]),(3, #[6,8,0,0,0,0,0]),(10, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(6, #[0,9,0,0,0,0,0]),(8, #[0,0,0,0,0,10,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,12,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[14,0,0,0,0,15,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,17]),(2, #[0,0,0,0,0,0,0])]
theorem q114 : FanoMRV.check 4 (block ps) p114 18 0 [266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_114 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q114
end ShanDenseSearch.Fano2435.Rep12
