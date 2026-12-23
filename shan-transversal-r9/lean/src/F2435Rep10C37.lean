import F2435Rep10C36
namespace ShanDenseSearch.Fano2435.Rep10
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q152 : FanoMRV.check 4 (block ps) p152 18 0 [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_152 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q152
def p154 : FanoMRV.Plan := #[(3, #[0,2,5,0,0,9,0]),(8, #[0,3,0,0,0,0,4]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,6,0,0,8,0,0]),(12, #[0,0,0,0,0,0,7]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,10,0,0,12,0,0]),(12, #[0,0,0,0,11,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q154 : FanoMRV.check 4 (block ps) p154 18 0 [208,4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_154 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [208,4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q154
def p155 : FanoMRV.Plan := #[(3, #[0,2,7,0,0,12,0]),(12, #[3,5,0,0,0,0,0]),(9, #[4,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(9, #[6,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[8,10,0,0,0,0,0]),(13, #[9,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[11,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[13,15,0,0,0,0,0]),(12, #[0,14,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(12, #[16,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q155 : FanoMRV.check 4 (block ps) p155 18 0 [2128,4616,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_155 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q155
theorem s10_153 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s10_154 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s10_155 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 4176 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 4176 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4616,4113,2305,1552,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p156 : FanoMRV.Plan := #[(8, #[2,0,0,0,4,0,0]),(12, #[0,0,0,0,3,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q156 : FanoMRV.check 4 (block ps) p156 18 0 [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s10_156 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4640,4113,2305,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q156
end ShanDenseSearch.Fano2435.Rep10
