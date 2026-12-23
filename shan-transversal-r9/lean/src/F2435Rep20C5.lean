import F2435Rep20C4
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
theorem s20_25 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · exact s20_26 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 2144 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 2144 = false := by decide +kernel
    simp [err] at ha
  · exact s20_27 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2128,2568,1538,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2128,2568,1538,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p28 : FanoMRV.Plan := #[(16, #[0,0,2,0,16,0,0]),(2, #[3,0,12,0,0,0,0]),(14, #[4,0,0,8,0,0,0]),(10, #[0,0,0,0,5,0,0]),(4, #[0,0,6,0,0,0,0]),(3, #[0,0,0,0,7,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,9,0,0,0,0]),(10, #[0,0,0,0,10,0,0]),(3, #[0,0,0,0,11,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[13,0,0,0,15,0,0]),(10, #[0,0,0,0,14,0,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[17,0,21,0,0,0,0]),(9, #[0,0,0,0,0,18,19]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,20]),(4, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,22]),(12, #[0,0,0,0,0,0,0])]
theorem q28 : FanoMRV.check 4 (block ps) p28 18 0 [4176,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_28 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q28
theorem s20_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 15 [208,336,592,1104,2128,4176,8272] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 208 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 208 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 336 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 336 = false := by decide +kernel
    simp [err] at ha
  · exact s20_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 1104 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 1104 = false := by decide +kernel
    simp [err] at ha
  · exact s20_25 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_28 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2568,1538,7,56,73,896,3200,12416,5376] 8272 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2568,1538,7,56,73,896,3200,12416,5376] 8272 = false := by decide +kernel
    simp [err] at ha
def p29 : FanoMRV.Plan := #[(9, #[0,0,0,0,2,3,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,4,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q29 : FanoMRV.check 4 (block ps) p29 18 0 [2576,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
end ShanDenseSearch.Fano2435.Rep20
