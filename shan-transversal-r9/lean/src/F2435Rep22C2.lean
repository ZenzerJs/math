import F2435Rep22C1
namespace ShanDenseSearch.Fano2435.Rep22
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s22_1 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 1 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s22_2 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_4 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_10 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_11 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p14 : FanoMRV.Plan := #[(14, #[0,0,0,0,0,2,0]),(3, #[0,0,0,3,10,12,0]),(2, #[0,0,0,4,6,8,0]),(15, #[0,0,5,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,7,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,9,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,11]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0])]
theorem q14 : FanoMRV.check 4 (block ps) p14 18 0 [2114,2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q14
def p15 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,0,0]),(3, #[0,0,0,3,9,11,0]),(4, #[0,0,0,0,4,7,0]),(15, #[0,0,0,5,0,0,0]),(16, #[0,0,0,0,0,0,6]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,8]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,12]),(13, #[0,0,0,0,0,0,0])]
theorem q15 : FanoMRV.check 4 (block ps) p15 18 0 [4162,2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_15 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q15
theorem s22_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s22_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s22_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p16 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q16 : FanoMRV.check 4 (block ps) p16 18 0 [2564,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s22_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q16
end ShanDenseSearch.Fano2435.Rep22
