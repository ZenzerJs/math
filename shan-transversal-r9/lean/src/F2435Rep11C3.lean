import F2435Rep11C2
namespace ShanDenseSearch.Fano2435.Rep11
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s11_2 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s11_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 1090 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 1090 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · exact s11_8 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p14 : FanoMRV.Plan := #[(3, #[0,2,0,0,0,0,0]),(14, #[0,0,0,3,0,0,0]),(10, #[4,0,0,0,0,0,0]),(12, #[5,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0])]
theorem q14 : FanoMRV.check 4 (block ps) p14 18 0 [4610,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q14
def p15 : FanoMRV.Plan := #[(3, #[0,0,2,0,0,0,0]),(10, #[0,0,0,3,0,0,0]),(14, #[4,0,0,0,0,0,0]),(8, #[5,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q15 : FanoMRV.check 4 (block ps) p15 18 0 [4612,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_15 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4612,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q15
def p19 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,10]),(14, #[3,0,0,0,0,0,7]),(15, #[0,0,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(16, #[0,0,0,0,6,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[8,0,0,0,0,9,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0]),(14, #[11,0,0,0,0,0,0]),(5, #[12,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [1036,138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1036,138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
def p20 : FanoMRV.Plan := #[(10, #[0,0,0,2,0,0,5]),(14, #[3,0,0,0,0,0,0]),(5, #[4,0,0,0,0,0,0]),(6, #[0,0,0,0,0,0,0]),(14, #[6,0,0,9,0,0,0]),(4, #[0,0,0,0,7,8,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,10,11,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0])]
theorem q20 : FanoMRV.check 4 (block ps) p20 18 0 [8204,138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s11_20 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8204,138,8449,4616,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q20
end ShanDenseSearch.Fano2435.Rep11
