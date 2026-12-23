import F2435Rep18C5
namespace ShanDenseSearch.Fano2435.Rep18
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [2564,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
def p30 : FanoMRV.Plan := #[(2, #[2,0,7,0,0,14,0]),(10, #[3,0,0,0,0,5,0]),(4, #[0,4,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,6,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,11,0]),(10, #[0,0,0,0,0,9,0]),(4, #[0,10,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(10, #[12,0,0,0,0,0,0]),(12, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[15,18,19,0,0,0,0]),(14, #[0,0,0,0,0,0,16]),(13, #[0,0,0,17,0,0,0]),(10, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,20]),(12, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [2144,592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(2, #[2,0,11,0,0,0,0]),(14, #[3,0,0,7,0,0,0]),(10, #[0,0,0,0,4,0,0]),(4, #[0,0,5,0,0,0,0]),(3, #[0,0,0,0,6,0,0]),(5, #[0,0,0,0,0,0,0]),(4, #[0,0,8,0,0,0,0]),(10, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,10,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[12,0,0,0,14,0,0]),(10, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [4192,592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
theorem s18_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 16 [224,352,608,1120,2144,4192,8288] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [592,2568,1538,7,56,73,896,3200,12416,5376] 224 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1538,7,56,73,896,3200,12416,5376] 224 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1538,7,56,73,896,3200,12416,5376] 352 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1538,7,56,73,896,3200,12416,5376] 352 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1538,7,56,73,896,3200,12416,5376] 608 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1538,7,56,73,896,3200,12416,5376] 608 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [592,2568,1538,7,56,73,896,3200,12416,5376] 1120 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1538,7,56,73,896,3200,12416,5376] 1120 = false := by decide +kernel
    simp [err] at ha
  · exact s18_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s18_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [592,2568,1538,7,56,73,896,3200,12416,5376] 8288 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [592,2568,1538,7,56,73,896,3200,12416,5376] 8288 = false := by decide +kernel
    simp [err] at ha
def p33 : FanoMRV.Plan := #[(2, #[2,0,7,0,14,0,0]),(10, #[3,0,0,0,0,5,0]),(4, #[0,4,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(4, #[0,6,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(8, #[8,0,0,0,0,11,0]),(10, #[0,0,0,0,0,9,0]),(4, #[0,10,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(10, #[12,0,0,0,0,0,0]),(13, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[15,18,19,0,0,0,0]),(14, #[0,0,0,0,0,0,16]),(12, #[0,0,0,17,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,20]),(13, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [608,2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s18_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [608,2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
end ShanDenseSearch.Fano2435.Rep18
