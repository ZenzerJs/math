import F2435Rep9C37
namespace ShanDenseSearch.Fano2435.Rep9
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s9_165 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [161,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 9 [162,290,546,1058,2082,4130,8226] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 162 = false := by decide +kernel
    simp [err] at ha
  · exact s9_166 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 546 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 546 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [161,2305,1568,7,56,73,896,3200,12416,5376] 1058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [161,2305,1568,7,56,73,896,3200,12416,5376] 1058 = false := by decide +kernel
    simp [err] at ha
  · exact s9_167 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_168 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s9_169 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p171 : FanoMRV.Plan := #[(13, #[2,0,0,0,5,0,0]),(4, #[0,3,0,4,0,0,0]),(14, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q171 : FanoMRV.check 4 (block ps) p171 18 0 [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_171 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q171
def p172 : FanoMRV.Plan := #[(9, #[2,0,0,0,5,0,0]),(4, #[0,0,3,4,0,0,0]),(10, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q172 : FanoMRV.check 4 (block ps) p172 18 0 [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_172 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q172
def p173 : FanoMRV.Plan := #[(16, #[2,0,0,0,13,0,0]),(3, #[0,3,8,0,12,0,0]),(4, #[0,4,0,5,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[6,0,0,0,0,0,0]),(12, #[0,0,0,0,0,7,0]),(7, #[0,0,0,0,0,0,0]),(4, #[0,0,9,10,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,11,0]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,14,16,0,0,0,0]),(3, #[0,15,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,0,17,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q173 : FanoMRV.check 4 (block ps) p173 18 0 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_173 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q173
def p174 : FanoMRV.Plan := #[(4, #[0,0,0,0,2,0,0]),(3, #[0,0,0,0,0,0,0])]
theorem q174 : FanoMRV.check 4 (block ps) p174 18 0 [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s9_174 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q174
end ShanDenseSearch.Fano2435.Rep9
