import F2435Rep22C4
namespace ShanDenseSearch.Fano2435.Rep22
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s22_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
def p29 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(3, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(4, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(3, #[10,15,0,0,0,17,0]),(14, #[0,0,0,0,0,0,11]),(10, #[0,0,0,12,0,0,0]),(4, #[0,13,0,0,0,0,0]),(2, #[0,0,0,0,14,0,0]),(8, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,16]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,18]),(9, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q29
def p30 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(3, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(4, #[0,5,0,0,0,0,0]),(10, #[0,0,0,6,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(3, #[10,13,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(11, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(16, #[0,0,2,0,12,0,0]),(3, #[3,8,0,0,10,0,0]),(14, #[0,0,0,0,0,0,4]),(10, #[0,0,0,5,0,0,0]),(4, #[0,6,0,0,0,0,0]),(2, #[0,0,0,0,0,7,0]),(9, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,9]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,11]),(8, #[0,0,0,0,0,0,0]),(3, #[13,16,0,0,0,0,0]),(14, #[0,0,0,0,0,0,14]),(11, #[0,0,0,0,0,15,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,17]),(12, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [4176,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
theorem s22_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s22_29 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s22_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p32 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [2576,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
def p33 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep22
