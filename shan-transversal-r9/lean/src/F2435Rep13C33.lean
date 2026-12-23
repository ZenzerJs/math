import F2435Rep13C32
namespace ShanDenseSearch.Fano2435.Rep13
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q145 : FanoMRV.check 4 (block ps) p145 18 0 [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_145 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q145
def p146 : FanoMRV.Plan := #[(9, #[2,0,0,0,7,0,0]),(10, #[0,0,0,0,3,5,0]),(12, #[4,0,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(12, #[0,0,0,6,0,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q146 : FanoMRV.check 4 (block ps) p146 18 0 [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_146 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q146
def p147 : FanoMRV.Plan := #[(16, #[2,0,0,0,8,0,0]),(9, #[0,3,0,0,6,0,7]),(12, #[4,0,0,0,0,0,0]),(3, #[5,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[9,13,0,0,0,0,15]),(13, #[0,10,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,12]),(14, #[0,0,0,0,0,0,0]),(12, #[14,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0])]
theorem q147 : FanoMRV.check 4 (block ps) p147 18 0 [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_147 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4616,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q147
def p148 : FanoMRV.Plan := #[(9, #[2,0,0,0,4,0,0]),(13, #[0,0,0,0,3,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q148 : FanoMRV.check 4 (block ps) p148 18 0 [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_148 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4624,4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q148
theorem s13_144 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s13_145 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_146 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_147 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s13_148 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p149 : FanoMRV.Plan := #[(3, #[0,2,3,4,5,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q149 : FanoMRV.check 4 (block ps) p149 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s13_149 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q149
end ShanDenseSearch.Fano2435.Rep13
