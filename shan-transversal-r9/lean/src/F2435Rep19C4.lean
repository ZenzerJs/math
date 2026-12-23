import F2435Rep19C3
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_4 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s19_5 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s19_8 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_13 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1537,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1537,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p18 : FanoMRV.Plan := #[(9, #[0,0,2,0,3,4,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q18 : FanoMRV.check 4 (block ps) p18 18 0 [2576,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q18
def p19 : FanoMRV.Plan := #[(8, #[0,0,2,0,3,4,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,6,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [2592,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
theorem s19_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s19_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p22 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,2,0]),(3, #[0,0,0,3,12,14,0]),(2, #[0,0,0,0,4,8,0]),(8, #[5,0,0,0,0,0,7]),(9, #[0,0,0,0,0,6,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[9,0,0,0,0,11,0]),(9, #[0,0,0,0,0,0,10]),(6, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [2114,2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q22
end ShanDenseSearch.Fano2435.Rep19
