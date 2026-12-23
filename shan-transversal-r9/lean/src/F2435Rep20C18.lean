import F2435Rep20C17
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p75 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q75 : FanoMRV.check 4 (block ps) p75 18 0 [2564,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_75 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q75
def p77 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,2,0]),(3, #[3,7,9,0,0,0,0]),(8, #[0,0,0,0,0,4,5]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,6,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [2128,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
def p78 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,0,0]),(3, #[3,8,12,0,0,0,0]),(4, #[0,4,6,0,0,0,0]),(13, #[0,0,0,0,0,0,5]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,7]),(12, #[0,0,0,0,0,0,0]),(4, #[9,0,11,0,0,0,0]),(13, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[13,15,0,0,0,0,0]),(9, #[0,0,0,0,0,0,14]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [4176,2568,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
theorem s20_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 592 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 592 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s20_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_78 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1552,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1552,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p79 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [2592,1552,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1552,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
end ShanDenseSearch.Fano2435.Rep20
