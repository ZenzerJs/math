import F2435Rep19C7
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_32 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s19_33 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · exact s19_35 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1540,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1540,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p36 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(14, #[0,0,0,0,0,0,0])]
theorem q36 : FanoMRV.check 4 (block ps) p36 18 0 [2562,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_36 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q36
def p38 : FanoMRV.Plan := #[(16, #[0,0,0,0,2,9,0]),(3, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(2, #[0,0,0,0,0,5,0]),(4, #[0,6,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(2, #[10,14,0,0,0,0,0]),(3, #[0,11,0,0,0,12,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0]),(3, #[15,0,0,0,0,16,0]),(14, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q38 : FanoMRV.check 4 (block ps) p38 18 0 [592,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_38 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q38
def p39 : FanoMRV.Plan := #[(16, #[0,0,2,0,0,9,0]),(3, #[3,7,0,0,0,0,0]),(14, #[0,0,0,0,0,0,4]),(2, #[0,0,0,0,5,0,0]),(4, #[0,6,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(14, #[0,0,0,0,0,0,0]),(3, #[10,15,0,0,0,0,0]),(14, #[0,0,0,0,0,0,11]),(2, #[0,0,0,0,12,0,0]),(11, #[0,0,0,0,0,13,0]),(12, #[14,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,16]),(12, #[0,0,0,0,0,0,0])]
theorem q39 : FanoMRV.check 4 (block ps) p39 18 0 [2128,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_39 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2128,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q39
def p40 : FanoMRV.Plan := #[(16, #[0,0,2,0,10,0,0]),(2, #[3,7,0,0,0,0,0]),(3, #[0,4,0,0,5,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(8, #[0,0,0,0,0,0,0]),(3, #[8,0,0,0,9,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(3, #[11,16,0,0,0,0,0]),(14, #[0,0,0,0,0,0,12]),(2, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,14,0]),(12, #[0,0,0,0,15,0,0]),(5, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,0,0,17]),(12, #[0,0,0,0,0,0,0])]
theorem q40 : FanoMRV.check 4 (block ps) p40 18 0 [4176,2568,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_40 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4176,2568,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q40
end ShanDenseSearch.Fano2435.Rep19
