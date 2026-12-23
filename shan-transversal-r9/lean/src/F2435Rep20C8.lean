import F2435Rep20C7
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s20_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · exact s20_34 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p39 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [2562,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p42 : FanoMRV.Plan := #[(2, #[2,7,0,0,0,14,0]),(14, #[3,0,0,0,0,5,0]),(4, #[0,0,4,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(4, #[0,0,6,0,0,0,0]),(10, #[0,0,0,0,0,0,0]),(13, #[8,0,0,0,0,11,0]),(14, #[0,0,0,0,0,9,0]),(4, #[0,0,10,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(14, #[12,0,0,0,0,0,0]),(8, #[13,0,0,0,0,0,0]),(4, #[0,0,0,0,0,0,0]),(4, #[15,18,20,0,0,0,0]),(10, #[0,0,0,0,0,0,16]),(3, #[0,0,0,0,0,17,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,19]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q42 : FanoMRV.check 4 (block ps) p42 18 0 [2144,592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_42 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2144,592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q42
def p43 : FanoMRV.Plan := #[(2, #[2,11,0,0,0,0,0]),(10, #[3,0,0,7,0,0,0]),(14, #[0,0,0,0,4,0,0]),(4, #[0,5,0,0,0,0,0]),(3, #[0,0,0,0,0,6,0]),(12, #[0,0,0,0,0,0,0]),(4, #[0,8,0,0,0,0,0]),(14, #[0,0,0,0,9,0,0]),(3, #[0,0,0,0,0,10,0]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,14,0,0]),(14, #[0,0,0,0,13,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q43 : FanoMRV.check 4 (block ps) p43 18 0 [4192,592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_43 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q43
end ShanDenseSearch.Fano2435.Rep20
