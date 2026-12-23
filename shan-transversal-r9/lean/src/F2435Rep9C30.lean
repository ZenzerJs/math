import F2435Rep9C29
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q134 : FanoMRV.check 4 (block ps) p134 18 0 [138,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_134 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q134
def p135 : FanoMRV.Plan := #[(4, #[2,0,0,0,4,10,0]),(2, #[3,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[5,0,0,8,0,0,0]),(2, #[6,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,9]),(8, #[0,0,0,0,0,0,0]),(12, #[11,0,0,14,0,0,0]),(2, #[12,0,0,0,0,13,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0])]
theorem q135 : FanoMRV.check 4 (block ps) p135 18 0 [266,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_135 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [266,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q135
def p136 : FanoMRV.Plan := #[(3, #[2,0,0,0,11,14,0]),(14, #[3,0,5,0,0,7,0]),(4, #[4,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,0,6,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[8,9,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,10,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(16, #[0,0,12,0,0,13,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,15,0,0,16,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q136 : FanoMRV.check 4 (block ps) p136 18 0 [2058,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2058,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q136
def p137 : FanoMRV.Plan := #[(3, #[2,0,0,0,12,15,0]),(14, #[3,0,6,0,0,7,0]),(4, #[4,0,0,0,0,0,0]),(8, #[5,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,8,10,0]),(4, #[0,0,0,0,9,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,11,0]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,13,0,0,14,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(15, #[0,0,16,0,0,17,0]),(6, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q137 : FanoMRV.check 4 (block ps) p137 18 0 [4106,8204,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_137 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q137
theorem s9_133 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_134 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_135 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · exact s9_136 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_137 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8204,2308,1544,7,56,73,896,3200,12416,5376] 8202 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8204,2308,1544,7,56,73,896,3200,12416,5376] 8202 = false := by decide +kernel
    simp [err] at ha
end ShanDenseSearch.Fano2435.Rep9
