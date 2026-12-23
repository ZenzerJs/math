import F2435Rep16C31
namespace ShanDenseSearch.Fano2435.Rep16
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s16_147 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q147
def p148 : FanoMRV.Plan := #[(9, #[2,7,0,0,12,0,13]),(13, #[0,3,0,0,4,0,5]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(14, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,9,0,10]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,11]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,14]),(10, #[0,0,0,0,0,0,0])]
theorem q148 : FanoMRV.check 4 (block ps) p148 18 0 [4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q148
def p149 : FanoMRV.Plan := #[(3, #[0,2,3,4,5,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
theorem s16_146 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s16_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 289 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 289 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 545 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 545 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 1057 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 1057 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1568,7,56,73,896,3200,12416,5376] 2081 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1568,7,56,73,896,3200,12416,5376] 2081 = false := by decide +kernel
    simp [err] at ha
  · exact s16_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s16_149 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p150 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q150 : FanoMRV.check 4 (block ps) p150 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s16_150 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q150
end ShanDenseSearch.Fano2435.Rep16
