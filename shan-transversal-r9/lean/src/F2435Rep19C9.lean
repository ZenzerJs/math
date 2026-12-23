import F2435Rep19C8
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_37 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s19_38 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s19_39 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_40 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1540,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1540,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p41 : FanoMRV.Plan := #[(9, #[0,0,2,0,0,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q41 : FanoMRV.check 4 (block ps) p41 18 0 [2576,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_41 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q41
def p42 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,4,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [2592,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
theorem s19_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s19_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_36 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · exact s19_37 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_41 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_42 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p46 : FanoMRV.Plan := #[(3, #[0,0,0,0,2,9,0]),(2, #[0,0,3,0,0,6,0]),(9, #[0,0,0,4,0,0,0]),(16, #[0,0,0,0,0,0,5]),(13, #[0,0,0,0,0,0,0]),(4, #[0,0,0,7,0,8,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,10,0,13,0,0]),(8, #[0,0,0,11,0,0,0]),(15, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(4, #[0,0,0,14,15,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0])]
theorem q46 : FanoMRV.check 4 (block ps) p46 18 0 [2116,578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_46 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2116,578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q46
def p47 : FanoMRV.Plan := #[(2, #[0,0,0,0,2,9,0]),(3, #[0,0,3,0,0,6,0]),(9, #[0,0,0,4,0,0,0]),(16, #[5,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(16, #[7,0,0,8,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(3, #[0,0,10,0,13,0,0]),(8, #[0,0,0,11,0,0,0]),(15, #[12,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[14,0,0,15,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep19
