import F2435Rep5C3
namespace ShanDenseSearch.Fano2435.Rep5
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s5_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s5_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s5_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s5_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p19 : FanoMRV.Plan := #[(2, #[0,2,7,12,0,19,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(8, #[0,0,8,0,0,9,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,11,0,0]),(12, #[0,0,0,0,0,0,0]),(15, #[0,0,13,0,0,17,0]),(16, #[0,0,0,0,0,14,0]),(3, #[15,0,0,0,0,0,0]),(6, #[0,0,0,0,16,0,0]),(7, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,18,0,0]),(4, #[0,0,0,0,0,0,0]),(8, #[0,0,20,0,0,21,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,22,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
def p20 : FanoMRV.Plan := #[(2, #[0,2,4,6,0,11,0]),(12, #[0,0,3,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,7,0,0,0,0]),(16, #[0,0,0,0,0,8,0]),(3, #[9,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,10]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,12,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [4113,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4113,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
def p21 : FanoMRV.Plan := #[(2, #[0,2,6,10,0,17,0]),(12, #[0,0,3,0,0,4,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,5,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,7,0,0,8,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,9,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(15, #[0,0,11,0,0,14,0]),(16, #[0,0,0,0,0,12,0]),(7, #[0,0,0,0,0,13,0]),(11, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,15,0,0]),(7, #[0,0,0,0,0,0,16]),(11, #[0,0,0,0,0,0,0]),(8, #[0,0,18,0,0,19,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,20,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [8209,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s5_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8209,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
end ShanDenseSearch.Fano2435.Rep5
