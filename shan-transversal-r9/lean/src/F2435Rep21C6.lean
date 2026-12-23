import F2435Rep21C5
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s21_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
def p33 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(4, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(10, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,6,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(4, #[10,14,0,0,0,16,0]),(14, #[0,0,0,0,0,0,11]),(10, #[0,0,0,12,0,0,0]),(3, #[0,13,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,15]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,17]),(9, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
def p34 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(4, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(10, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,0,6,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(4, #[10,13,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(11, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0])]
theorem q34 : FanoMRV.check 4 (block ps) p34 18 0 [2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_34 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q34
def p35 : FanoMRV.Plan := #[(16, #[0,0,2,0,11,0,0]),(4, #[3,7,0,0,9,0,0]),(14, #[0,0,0,0,0,0,4]),(10, #[0,0,0,5,0,0,0]),(3, #[0,6,0,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,0,0,0]),(4, #[12,15,0,0,0,0,0]),(14, #[0,0,0,0,0,0,13]),(11, #[0,0,0,0,0,14,0]),(2, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,16]),(12, #[0,0,0,0,0,0,0])]
theorem q35 : FanoMRV.check 4 (block ps) p35 18 0 [4176,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_35 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q35
theorem s21_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s21_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s21_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p36 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [2576,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p37 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep21
