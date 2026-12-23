import F2435Rep10C38
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s10_147 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2305,2306,2308,2312,2320,2336,2368] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2306 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2306 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2308 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2308 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2312 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2312 = false := by decide +kernel
    simp [err] at ha
  · exact s10_158 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1552,7,56,73,896,3200,12416,5376] 2368 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1552,7,56,73,896,3200,12416,5376] 2368 = false := by decide +kernel
    simp [err] at ha
def p161 : FanoMRV.Plan := #[(9, #[0,2,0,0,8,9,17]),(12, #[3,0,0,0,0,0,0]),(4, #[4,0,0,5,0,0,0]),(10, #[0,0,0,0,0,0,0]),(10, #[6,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,7]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[10,0,0,0,0,12,0]),(4, #[11,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(3, #[0,0,0,13,0,0,0]),(2, #[14,0,0,0,0,0,0]),(15, #[0,0,15,0,0,0,0]),(4, #[0,0,0,16,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(3, #[0,0,0,19,0,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q161 : FanoMRV.check 4 (block ps) p161 18 0 [161,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_161 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q161
def p163 : FanoMRV.Plan := #[(13, #[2,0,0,0,8,0,0]),(14, #[0,0,0,0,3,5,0]),(8, #[4,0,0,0,0,0,0]),(7, #[0,0,0,0,0,0,0]),(8, #[0,0,0,6,0,0,0]),(4, #[0,0,7,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q163 : FanoMRV.check 4 (block ps) p163 18 0 [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_163 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q163
def p164 : FanoMRV.Plan := #[(9, #[2,0,0,0,8,0,0]),(10, #[0,0,0,0,3,5,0]),(12, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,6,0,0,0]),(4, #[0,7,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q164 : FanoMRV.check 4 (block ps) p164 18 0 [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_164 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q164
def p166 : FanoMRV.Plan := #[(3, #[0,2,5,0,9,0,0]),(9, #[0,3,0,0,0,0,4]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,6,0,0,8,0,0]),(13, #[0,0,0,0,0,0,7]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,10,0,0,12,0,0]),(13, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q166 : FanoMRV.check 4 (block ps) p166 18 0 [224,4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_166 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [224,4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q166
end ShanDenseSearch.Fano2435.Rep10
