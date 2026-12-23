import F2435Rep13C23
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s13_102 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_103 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4610 = false := by decide +kernel
    simp [err] at ha
  · exact s13_104 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4616 = false := by decide +kernel
    simp [err] at ha
  · exact s13_105 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4106,2306,1544,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p107 : FanoMRV.Plan := #[(3, #[2,0,10,0,14,16,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,0,4,7,0,0,0]),(4, #[0,0,0,0,5,6,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,8,9,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,11,12,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,13,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(9, #[0,0,0,0,0,0,0])]
theorem q107 : FanoMRV.check 4 (block ps) p107 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_107 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q107
theorem s13_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s13_97 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s13_102 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_107 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p110 : FanoMRV.Plan := #[(12, #[0,0,2,3,0,9,12]),(9, #[0,0,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[5,0,0,8,0,0,0]),(15, #[6,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,7]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,11,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(2, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
def p111 : FanoMRV.Plan := #[(4, #[2,0,0,0,5,7,0]),(14, #[0,0,0,0,0,0,3]),(10, #[0,4,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep13
