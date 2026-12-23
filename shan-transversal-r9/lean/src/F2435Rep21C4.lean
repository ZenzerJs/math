import F2435Rep21C3
namespace ShanDenseSearch.Fano2435.Rep21
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p22 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(4, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(4, #[10,0,14,0,0,16,0]),(10, #[0,0,0,0,0,0,11]),(14, #[0,0,0,12,0,0,0]),(3, #[0,0,13,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,15]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,17]),(13, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q22
def p23 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(4, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,5,0,0,0]),(2, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(4, #[10,0,13,0,0,0,0]),(10, #[0,0,0,0,0,0,11]),(7, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
def p24 : FanoMRV.Plan := #[(16, #[0,0,2,0,11,0,0]),(4, #[3,0,7,0,9,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,5,0,0,0]),(3, #[0,0,6,0,0,0,0]),(2, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(4, #[12,0,15,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(7, #[0,0,0,0,0,14,0]),(2, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
theorem s21_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s21_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s21_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s21_24 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p25 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q25 : FanoMRV.check 4 (block ps) p25 18 0 [2576,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s21_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q25
def p26 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [2592,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep21
