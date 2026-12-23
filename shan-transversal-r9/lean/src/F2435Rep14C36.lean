import F2435Rep14C35
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_163 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 9 [162,290,546,1058,2082,4130,8226] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 162 = false := by decide +kernel
    simp [err] at ha
  · exact s14_164 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 546 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 546 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 1058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 1058 = false := by decide +kernel
    simp [err] at ha
  · exact s14_165 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_166 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_167 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p169 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(14, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q169 : FanoMRV.check 4 (block ps) p169 18 0 [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_169 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q169
def p170 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(10, #[0,0,0,0,3,4,0]),(3, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q170 : FanoMRV.check 4 (block ps) p170 18 0 [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_170 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q170
def p171 : FanoMRV.Plan := #[(16, #[2,0,0,0,12,0,0]),(3, #[3,0,0,10,0,0,0]),(5, #[4,0,8,0,0,0,0]),(10, #[0,5,0,0,0,0,7]),(14, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,9,0]),(15, #[0,0,0,0,0,0,0]),(8, #[11,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[13,17,0,0,0,0,20]),(13, #[0,14,0,0,0,0,15]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,16]),(14, #[0,0,0,0,0,0,0]),(12, #[18,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,21]),(10, #[0,0,0,0,0,0,0])]
theorem q171 : FanoMRV.check 4 (block ps) p171 18 0 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_171 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q171
def p172 : FanoMRV.Plan := #[(9, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q172 : FanoMRV.check 4 (block ps) p172 18 0 [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_172 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q172
end ShanDenseSearch.Fano2435.Rep14
