import F2435Rep9C30
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_120 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s9_121 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s9_126 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_133 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p141 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,12]),(4, #[3,8,11,0,0,0,0]),(12, #[0,4,0,0,0,0,0]),(9, #[0,5,0,0,0,0,0]),(2, #[6,0,0,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(14, #[0,0,0,0,0,0,0]),(2, #[0,9,0,0,0,0,0]),(3, #[0,0,0,0,10,0,0]),(13, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,13,0]),(8, #[0,0,0,0,0,0,14]),(9, #[0,0,0,0,0,0,0])]
theorem q141 : FanoMRV.check 4 (block ps) p141 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_141 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q141
def p142 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,12]),(4, #[3,8,9,0,0,0,0]),(8, #[0,4,0,0,0,0,0]),(13, #[0,5,0,0,0,0,0]),(2, #[6,0,0,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(10, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(2, #[0,0,10,0,0,0,0]),(3, #[0,0,0,0,11,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0])]
theorem q142 : FanoMRV.check 4 (block ps) p142 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_142 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q142
def p143 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,5,0]),(5, #[0,0,0,0,0,3,0]),(12, #[0,0,0,0,0,0,4]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q143 : FanoMRV.check 4 (block ps) p143 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_143 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q143
end ShanDenseSearch.Fano2435.Rep9
