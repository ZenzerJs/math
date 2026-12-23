import F2435Rep14C36
namespace ShanDenseSearch.Fano2435.Rep14
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s14_168 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s14_169 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_170 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_171 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s14_172 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p174 : FanoMRV.Plan := #[(13, #[2,5,0,0,0,0,0]),(14, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0])]
theorem q174 : FanoMRV.check 4 (block ps) p174 18 0 [9218,8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_174 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9218,8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q174
def p175 : FanoMRV.Plan := #[(9, #[2,5,0,0,0,0,0]),(10, #[0,3,0,0,0,0,4]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,6]),(12, #[0,0,0,0,0,0,0])]
theorem q175 : FanoMRV.check 4 (block ps) p175 18 0 [9220,8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_175 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9220,8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q175
def p176 : FanoMRV.Plan := #[(16, #[2,7,0,0,0,0,0]),(4, #[0,3,5,0,0,0,0]),(12, #[0,0,0,0,0,0,4]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(4, #[0,8,10,0,12,0,0]),(13, #[0,0,0,0,9,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,11,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,13,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q176 : FanoMRV.check 4 (block ps) p176 18 0 [9224,8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_176 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9224,8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q176
def p177 : FanoMRV.Plan := #[(9, #[2,4,0,0,0,0,0]),(13, #[0,3,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[5,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q177 : FanoMRV.check 4 (block ps) p177 18 0 [9232,8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s14_177 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [9232,8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q177
end ShanDenseSearch.Fano2435.Rep14
