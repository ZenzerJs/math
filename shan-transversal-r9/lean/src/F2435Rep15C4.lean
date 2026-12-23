import F2435Rep15C3
namespace ShanDenseSearch.Fano2435.Rep15
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s15_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8706,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s15_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8706,2312,1537,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8706,2312,1537,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [8706,2312,1537,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8706,2312,1537,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · exact s15_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8706,2312,1537,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8706,2312,1537,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · exact s15_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [8706,2312,1537,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [8706,2312,1537,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p18 : FanoMRV.Plan := #[(10, #[0,0,2,6,0,0,11]),(8, #[0,0,0,3,0,0,5]),(9, #[0,0,0,0,0,0,4]),(14, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(14, #[7,0,0,0,0,9,0]),(8, #[0,0,8,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,10,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,12,13,0,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,14,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q18 : FanoMRV.check 4 (block ps) p18 18 0 [8708,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8708,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q18
def p19 : FanoMRV.Plan := #[(15, #[0,0,0,0,0,0,2]),(16, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [8712,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8712,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
def p20 : FanoMRV.Plan := #[(16, #[0,0,0,0,0,0,2]),(9, #[0,0,3,4,0,0,0]),(12, #[0,0,0,0,0,0,0]),(13, #[0,0,5,0,0,0,0]),(12, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [8720,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8720,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
def p21 : FanoMRV.Plan := #[(15, #[0,0,0,0,0,0,2]),(8, #[0,0,3,4,0,0,0]),(13, #[0,0,0,0,0,0,0]),(12, #[0,0,5,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q21 : FanoMRV.check 4 (block ps) p21 18 0 [8736,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s15_21 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8736,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q21
end ShanDenseSearch.Fano2435.Rep15
