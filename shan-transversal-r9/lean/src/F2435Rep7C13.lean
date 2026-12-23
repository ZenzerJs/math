import F2435Rep7C12
namespace ShanDenseSearch.Fano2435.Rep7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s7_61 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s7_62 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 2562 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 2562 = false := by decide +kernel
    simp [err] at ha
  · exact s7_63 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s7_64 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_65 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [138,2306,1544,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [138,2306,1544,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p66 : FanoMRV.Plan := #[(2, #[2,0,7,0,9,11,0]),(10, #[0,0,3,0,0,0,0]),(14, #[0,0,0,0,0,4,0]),(3, #[0,0,0,5,0,0,0]),(8, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,8,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q66 : FanoMRV.check 4 (block ps) p66 18 0 [4106,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_66 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q66
def p67 : FanoMRV.Plan := #[(2, #[2,0,9,0,13,17,0]),(10, #[0,0,3,0,0,6,0]),(14, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(8, #[0,0,10,0,0,11,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,12,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,14,0,0,15,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,16,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,18,0,0,19,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,20,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q67 : FanoMRV.check 4 (block ps) p67 18 0 [8202,2306,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_67 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q67
theorem s7_60 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s7_61 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s7_66 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_67 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p70 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,6,0]),(10, #[0,0,0,0,0,3,0]),(3, #[0,0,0,4,0,0,0]),(7, #[0,0,0,0,5,0,0]),(5, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,7,0,0]),(12, #[0,0,8,9,0,0,12]),(9, #[0,0,0,0,0,0,0]),(9, #[10,0,0,0,0,0,0]),(4, #[0,0,0,11,0,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep7
