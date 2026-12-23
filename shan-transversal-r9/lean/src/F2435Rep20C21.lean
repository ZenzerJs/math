import F2435Rep20C20
namespace ShanDenseSearch.Fano2435.Rep20
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s20_81 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2561,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 194 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 194 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · exact s20_82 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · exact s20_85 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s20_88 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2561,1568,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2561,1568,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p89 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,4,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q89 : FanoMRV.check 4 (block ps) p89 18 0 [2562,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_89 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q89
def p90 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,4,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q90 : FanoMRV.check 4 (block ps) p90 18 0 [2564,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_90 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q90
def p92 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,2,0]),(2, #[3,12,16,0,0,0,0]),(4, #[4,6,9,0,0,0,0]),(10, #[0,0,0,0,5,0,0]),(14, #[0,0,0,0,0,0,0]),(14, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,8]),(3, #[0,0,0,0,0,0,0]),(10, #[0,0,0,0,10,0,0]),(8, #[0,0,0,0,0,0,11]),(3, #[0,0,0,0,0,0,0]),(13, #[13,0,0,0,15,0,0]),(4, #[0,0,14,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[17,0,0,0,19,0,0]),(4, #[0,18,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q92 : FanoMRV.check 4 (block ps) p92 18 0 [592,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_92 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [592,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q92
def p95 : FanoMRV.Plan := #[(3, #[2,10,12,0,0,0,0]),(6, #[3,6,0,0,0,0,0]),(9, #[0,0,0,0,0,4,5]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,7,8]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,9,0]),(8, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,11]),(13, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,13]),(9, #[0,0,0,0,0,0,0])]
theorem q95 : FanoMRV.check 4 (block ps) p95 18 0 [4609,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_95 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4609,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q95
def p96 : FanoMRV.Plan := #[(13, #[2,0,0,0,0,5,0]),(3, #[0,0,3,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[6,0,0,0,0,0,0]),(3, #[0,0,7,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q96 : FanoMRV.check 4 (block ps) p96 18 0 [4610,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s20_96 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2144,4176,2568,1568,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q96
end ShanDenseSearch.Fano2435.Rep20
