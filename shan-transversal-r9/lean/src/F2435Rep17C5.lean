import F2435Rep17C4
namespace ShanDenseSearch.Fano2435.Rep17
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p23 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,0,0]),(4, #[0,0,0,3,12,14,0]),(2, #[0,0,0,0,4,8,0]),(16, #[0,0,0,5,0,0,0]),(15, #[0,0,0,0,0,0,6]),(9, #[0,0,0,0,7,0,0]),(7, #[0,0,0,0,0,0,0]),(15, #[0,0,0,9,0,0,0]),(16, #[0,0,0,0,0,0,10]),(8, #[0,0,0,0,11,0,0]),(7, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,13]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [4162,2561,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
theorem s17_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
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
  · exact s17_22 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s17_23 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1538,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1538,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p24 : FanoMRV.Plan := #[(8, #[0,0,0,0,2,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(10, #[0,0,0,0,0,0,0])]
theorem q24 : FanoMRV.check 4 (block ps) p24 18 0 [2564,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_24 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q24
def p26 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,10,0]),(4, #[3,0,8,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(2, #[0,0,0,0,0,5,0]),(14, #[0,0,0,6,0,0,0]),(3, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(2, #[11,0,15,0,0,0,0]),(4, #[0,0,12,0,0,13,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,14]),(13, #[0,0,0,0,0,0,0]),(4, #[16,0,0,0,0,17,0]),(10, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q26 : FanoMRV.check 4 (block ps) p26 18 0 [592,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_26 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q26
def p27 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,10,0]),(4, #[3,0,8,0,0,0,0]),(10, #[0,0,0,0,0,0,4]),(2, #[0,0,0,0,5,0,0]),(14, #[0,0,0,6,0,0,0]),(3, #[0,0,0,0,0,7,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,9]),(10, #[0,0,0,0,0,0,0]),(4, #[11,0,15,0,0,0,0]),(10, #[0,0,0,0,0,0,12]),(2, #[0,0,0,0,13,0,0]),(7, #[0,0,0,0,0,14,0]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,0,0,16]),(8, #[0,0,0,0,0,0,0])]
theorem q27 : FanoMRV.check 4 (block ps) p27 18 0 [2128,2568,1538,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s17_27 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1538,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q27
end ShanDenseSearch.Fano2435.Rep17
