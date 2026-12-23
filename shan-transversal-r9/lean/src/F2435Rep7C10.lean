import F2435Rep7C9
namespace ShanDenseSearch.Fano2435.Rep7
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s7_49 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q49
def p50 : FanoMRV.Plan := #[(13, #[0,0,0,0,2,3,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,4,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q50 : FanoMRV.check 4 (block ps) p50 18 0 [2576,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_50 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2576,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q50
def p51 : FanoMRV.Plan := #[(12, #[0,0,0,0,2,3,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q51 : FanoMRV.check 4 (block ps) p51 18 0 [2592,140,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_51 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q51
theorem s7_47 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [140,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s7_48 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_49 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2564 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2564 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s7_50 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s7_51 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [140,2312,1540,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [140,2312,1540,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p52 : FanoMRV.Plan := #[(2, #[2,12,0,0,14,16,0]),(14, #[0,0,0,0,3,0,0]),(10, #[0,0,0,0,0,4,0]),(12, #[5,7,0,0,0,0,10]),(4, #[0,0,0,0,6,0,0]),(6, #[0,0,0,0,0,0,0]),(9, #[8,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,9]),(15, #[0,0,0,0,0,0,0]),(6, #[0,0,0,0,0,11,0]),(7, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,13,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,15,0,0]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,17,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q52 : FanoMRV.check 4 (block ps) p52 18 0 [4108,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_52 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4108,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q52
def p53 : FanoMRV.Plan := #[(2, #[2,9,0,0,13,17,0]),(14, #[0,0,0,0,3,6,0]),(10, #[0,0,0,0,0,4,0]),(5, #[0,0,0,0,0,5,0]),(6, #[0,0,0,0,0,0,0]),(10, #[0,0,7,0,0,0,0]),(5, #[0,0,0,0,0,0,8]),(6, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,10,11,0]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,12,0,0]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,14,15,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,16,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,18,19,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,20,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q53 : FanoMRV.check 4 (block ps) p53 18 0 [8204,2312,1540,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s7_53 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,2312,1540,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q53
end ShanDenseSearch.Fano2435.Rep7
