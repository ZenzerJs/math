import F2435Rep15C22
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_86 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2306,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_87 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2306,1544,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2306,1544,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · exact s15_95 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s15_106 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p110 : FanoMRV.Plan := #[(14, #[0,0,0,2,0,0,13]),(10, #[3,0,0,0,7,0,11]),(12, #[0,0,4,0,0,0,5]),(9, #[0,0,0,0,0,0,0]),(13, #[0,0,6,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(3, #[0,8,0,0,0,0,0]),(12, #[0,0,9,0,0,0,10]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(5, #[0,0,0,12,0,0,0]),(6, #[0,0,0,0,0,0,0]),(10, #[14,0,0,0,17,0,0]),(12, #[0,0,15,16,0,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(3, #[0,18,0,0,0,0,0]),(12, #[0,0,19,20,0,0,0]),(13, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q110 : FanoMRV.check 4 (block ps) p110 18 0 [8449,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_110 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8449,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q110
def p111 : FanoMRV.Plan := #[(13, #[0,0,0,2,0,0,4]),(16, #[0,0,0,0,0,0,3]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q111 : FanoMRV.check 4 (block ps) p111 18 0 [8464,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_111 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8464,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q111
def p112 : FanoMRV.Plan := #[(12, #[0,0,0,2,0,0,4]),(15, #[0,0,0,0,0,0,3]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q112 : FanoMRV.check 4 (block ps) p112 18 0 [8480,266,140,2308,1544,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_112 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8480,266,140,2308,1544,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q112
end ShanDenseSearch.Fano2435.Rep15
