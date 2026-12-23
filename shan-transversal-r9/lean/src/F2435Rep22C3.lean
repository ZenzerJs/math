import F2435Rep22C2
namespace ShanDenseSearch.Fano2435.Rep22
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p18 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(3, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(4, #[0,0,5,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(3, #[10,0,15,0,0,17,0]),(10, #[0,0,0,0,0,0,11]),(14, #[0,0,0,12,0,0,0]),(4, #[0,0,13,0,0,0,0]),(2, #[0,0,0,0,14,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,16]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,18]),(13, #[0,0,0,0,0,0,0])]
theorem q18 : FanoMRV.check 4 (block ps) p18 18 0 [592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q18
def p19 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(3, #[3,0,7,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(4, #[0,0,5,0,0,0,0]),(14, #[0,0,0,6,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(10, #[0,0,0,0,0,0,0]),(3, #[10,0,13,0,0,0,0]),(10, #[0,0,0,0,0,0,11]),(7, #[0,0,0,0,0,12,0]),(2, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,14]),(8, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
def p20 : FanoMRV.Plan := #[(16, #[0,0,2,0,12,0,0]),(3, #[3,0,8,0,10,0,0]),(10, #[0,0,0,0,0,0,4]),(14, #[0,0,0,5,0,0,0]),(4, #[0,0,6,0,0,0,0]),(2, #[0,0,0,0,0,7,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(3, #[13,0,16,0,0,0,0]),(10, #[0,0,0,0,0,0,14]),(7, #[0,0,0,0,0,15,0]),(2, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,17]),(8, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
theorem s22_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s22_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s22_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_20 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p21 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [2576,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
def p22 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [2592,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep22
