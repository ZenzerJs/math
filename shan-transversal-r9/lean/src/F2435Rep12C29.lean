import F2435Rep12C28
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 11 [140,268,524,1036,2060,4108,8204] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_113 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s12_118 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s12_123 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p127 : FanoMRV.Plan := #[(11, #[0,0,0,0,0,2,12]),(3, #[3,6,8,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(4, #[0,0,5,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,7,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[9,11,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,13,0]),(8, #[0,0,0,0,0,0,14]),(9, #[0,0,0,0,0,0,0])]
theorem q127 : FanoMRV.check 4 (block ps) p127 18 0 [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_127 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q127
def p128 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,0,12]),(3, #[3,6,10,0,0,0,0]),(8, #[0,0,4,0,0,0,0]),(4, #[0,5,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(4, #[7,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(8, #[0,0,11,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0])]
theorem q128 : FanoMRV.check 4 (block ps) p128 18 0 [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_128 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4106,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q128
def p129 : FanoMRV.Plan := #[(11, #[2,0,0,0,0,5,0]),(5, #[0,0,0,0,0,3,0]),(12, #[0,0,0,0,0,0,4]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,0,0,0])]
theorem q129 : FanoMRV.check 4 (block ps) p129 18 0 [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_129 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,4192,208,2312,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q129
end ShanDenseSearch.Fano2435.Rep12
