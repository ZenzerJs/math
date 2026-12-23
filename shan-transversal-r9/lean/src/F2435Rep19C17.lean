import F2435Rep19C16
namespace ShanDenseSearch.Fano2435.Rep19
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s19_76 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2114,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q76
def p77 : FanoMRV.Plan := #[(14, #[0,0,2,0,10,0,0]),(2, #[0,0,0,3,7,0,0]),(3, #[0,4,0,0,6,0,0]),(13, #[0,0,0,0,0,0,5]),(8, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,8,0,9,0,0,0]),(13, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,0]),(3, #[0,0,0,11,16,0,0]),(16, #[0,0,0,0,0,0,12]),(2, #[0,0,13,0,0,0,0]),(6, #[0,0,0,0,0,14,0]),(9, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,0,0,17]),(9, #[0,0,0,0,0,0,0])]
theorem q77 : FanoMRV.check 4 (block ps) p77 18 0 [4162,2561,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_77 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4162,2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q77
theorem s19_74 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s19_75 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s19_76 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s19_77 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p78 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q78 : FanoMRV.check 4 (block ps) p78 18 0 [2562,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_78 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q78
def p79 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q79 : FanoMRV.check 4 (block ps) p79 18 0 [2564,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_79 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q79
def p82 : FanoMRV.Plan := #[(2, #[2,9,16,0,0,0,0]),(3, #[0,3,6,0,0,0,0]),(14, #[0,0,0,4,0,0,0]),(13, #[0,0,0,0,0,0,5]),(4, #[0,0,0,0,0,0,0]),(10, #[0,0,0,7,0,0,0]),(9, #[0,0,0,0,0,0,8]),(4, #[0,0,0,0,0,0,0]),(3, #[10,0,14,0,0,0,0]),(14, #[0,0,0,11,0,0,0]),(4, #[0,0,12,0,0,0,0]),(10, #[0,0,0,0,0,0,13]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,15]),(12, #[0,0,0,0,0,0,0]),(3, #[17,21,0,0,0,0,0]),(10, #[0,0,0,18,0,0,0]),(4, #[0,19,0,0,0,0,0]),(14, #[0,0,0,0,0,0,20]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,22]),(8, #[0,0,0,0,0,0,0])]
theorem q82 : FanoMRV.check 4 (block ps) p82 18 0 [4192,592,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s19_82 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4192,592,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q82
end ShanDenseSearch.Fano2435.Rep19
