import F2435Rep11C42
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_182 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4129,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [4609,4610,4612,4616,4624,4640,4672] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4609 = false := by decide +kernel
    simp [err] at ha
  · exact s11_183 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_184 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_185 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_186 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4640 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4129,2305,1568,7,56,73,896,3200,12416,5376] 4672 = false := by decide +kernel
    simp [err] at ha
def p187 : FanoMRV.Plan := #[(9, #[2,7,0,0,13,14,0]),(4, #[0,3,0,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,5]),(11, #[0,6,0,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[8,0,0,0,0,0,0]),(10, #[9,0,0,0,0,0,0]),(7, #[0,0,0,10,0,0,0]),(16, #[0,0,0,0,11,0,0]),(11, #[0,12,0,0,0,0,0]),(5, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(3, #[0,15,0,16,0,0,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,17,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q187 : FanoMRV.check 4 (block ps) p187 18 0 [8225,2305,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_187 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8225,2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q187
theorem s11_176 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 6 [161,289,545,1057,2081,4129,8225] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_177 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s11_182 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s11_187 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p188 : FanoMRV.Plan := #[(8, #[2,0,0,0,0,4,0]),(12, #[0,0,0,0,0,3,0]),(15, #[0,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q188 : FanoMRV.check 4 (block ps) p188 18 0 [2336,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_188 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2336,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q188
end ShanDenseSearch.Fano2435.Rep11
