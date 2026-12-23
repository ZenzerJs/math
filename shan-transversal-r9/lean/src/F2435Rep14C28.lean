import F2435Rep14C27
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s14_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 268 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 268 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 524 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 524 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 1036 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 1036 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2308,1544,7,56,73,896,3200,12416,5376] 2060 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2308,1544,7,56,73,896,3200,12416,5376] 2060 = false := by decide +kernel
    simp [err] at ha
  · exact s14_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_131 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p135 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,13]),(3, #[3,6,9,0,0,0,0]),(12, #[0,0,0,4,0,0,0]),(4, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[7,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,10,0,0]),(5, #[0,0,0,11,0,0,0]),(9, #[0,0,0,12,0,0,0]),(4, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,14,0]),(8, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0])]
theorem q135 : FanoMRV.check 4 (block ps) p135 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_135 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q135
def p136 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,13]),(3, #[3,6,10,0,0,0,0]),(8, #[0,0,0,4,0,0,0]),(4, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,7,0,0]),(5, #[0,0,0,8,0,0,0]),(13, #[0,0,0,9,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[11,12,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,14]),(13, #[0,0,0,0,0,0,0])]
theorem q136 : FanoMRV.check 4 (block ps) p136 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_136 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q136
def p137 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,5,0]),(5, #[0,0,0,0,0,3,0]),(12, #[0,0,0,0,0,0,4]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q137 : FanoMRV.check 4 (block ps) p137 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_137 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q137
end ShanDenseSearch.Fano2435.Rep14
