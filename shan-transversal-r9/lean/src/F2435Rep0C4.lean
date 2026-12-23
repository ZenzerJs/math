import F2435Rep0C3
namespace ShanDenseSearch.Fano2435.Rep0
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s0_13 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 2 [2561,2562,2564,2568,2576,2592,2624] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2561 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2561 = false := by decide +kernel
    simp [err] at ha
  · exact s0_14 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2568 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2568 = false := by decide +kernel
    simp [err] at ha
  · exact s0_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · exact s0_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2312,1537,7,56,73,896,3200,12416,5376] 2624 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2312,1537,7,56,73,896,3200,12416,5376] 2624 = false := by decide +kernel
    simp [err] at ha
def p20 : FanoMRV.Plan := #[(12, #[0,0,2,0,0,3,0]),(9, #[0,0,0,0,0,0,0]),(14, #[0,0,4,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [2562,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2562,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
def p21 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(10, #[0,0,4,0,0,0,0]),(9, #[0,0,0,0,5,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [2564,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2564,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
def p22 : FanoMRV.Plan := #[(15, #[0,0,2,0,0,8,0]),(16, #[0,0,0,0,0,3,0]),(3, #[0,4,6,0,0,0,0]),(13, #[0,0,0,0,5,0,0]),(8, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,7,0,0]),(12, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,9,0,0]),(8, #[0,0,10,11,0,0,14]),(13, #[0,0,0,0,0,0,0]),(13, #[12,0,0,0,0,0,0]),(7, #[13,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q22 : FanoMRV.check 4 (block ps) p22 18 0 [2568,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_22 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2568,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q22
def p23 : FanoMRV.Plan := #[(8, #[0,0,2,0,0,3,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,4,0,0,0,0]),(15, #[0,0,0,0,0,0,0])]
theorem q23 : FanoMRV.check 4 (block ps) p23 18 0 [2592,145,2320,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s0_23 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2592,145,2320,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q23
end ShanDenseSearch.Fano2435.Rep0
