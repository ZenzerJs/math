import F2435Rep23C4
namespace ShanDenseSearch.Fano2435.Rep23
set_option maxRecDepth 20000
set_option maxHeartbeats 0
def p30 : FanoMRV.Plan := #[(14, #[0,0,0,0,2,9,0]),(2, #[0,0,0,0,3,6,0]),(4, #[0,0,0,4,0,5,0]),(15, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(4, #[0,0,0,7,8,0,0]),(16, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(2, #[0,0,10,0,13,16,0]),(3, #[0,0,0,0,11,12,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(15, #[14,0,0,15,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(15, #[0,0,0,17,0,0,19]),(16, #[18,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[0,0,0,20,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q30 : FanoMRV.check 4 (block ps) p30 18 0 [578,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_30 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [578,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q30
def p31 : FanoMRV.Plan := #[(14, #[0,0,2,0,0,11,0]),(2, #[0,0,0,0,3,7,0]),(3, #[0,4,0,0,0,6,0]),(9, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,8,0,0,10,0,0]),(8, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,12,16,0]),(3, #[0,0,0,0,0,13,0]),(7, #[0,0,0,0,0,0,14]),(6, #[0,0,0,0,0,15,0]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,17,0,0]),(7, #[0,0,0,0,0,0,18]),(5, #[0,0,0,0,0,19,0]),(16, #[0,0,0,0,0,0,0])]
theorem q31 : FanoMRV.check 4 (block ps) p31 18 0 [2114,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_31 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q31
def p32 : FanoMRV.Plan := #[(14, #[0,0,2,0,14,0,0]),(2, #[0,3,0,0,6,10,0]),(3, #[0,0,0,0,4,5,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[0,7,0,0,0,9,0]),(9, #[0,0,8,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,11,0,0,13,0,0]),(8, #[0,0,12,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,0,0,0,0,0]),(2, #[0,0,0,0,15,18,0]),(3, #[0,0,0,0,0,16,0]),(16, #[0,0,17,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,19,0,0]),(15, #[0,0,20,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q32 : FanoMRV.check 4 (block ps) p32 18 0 [4162,2561,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q32
theorem s23_29 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s23_30 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s23_31 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s23_32 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1544,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1544,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p33 : FanoMRV.Plan := #[(12, #[0,0,2,0,3,4,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q33 : FanoMRV.check 4 (block ps) p33 18 0 [2562,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s23_33 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q33
end ShanDenseSearch.Fano2435.Rep23
