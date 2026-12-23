import F2435Rep12C2
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_2 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [2305,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_3 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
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
  · exact s12_8 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [2305,1537,7,56,73,896,3200,12416,5376] 8258 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [2305,1537,7,56,73,896,3200,12416,5376] 8258 = false := by decide +kernel
    simp [err] at ha
def p15 : FanoMRV.Plan := #[(7, #[0,0,0,2,0,0,9]),(3, #[0,0,0,3,5,7,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,10,13,0]),(9, #[0,0,0,11,0,0,0]),(16, #[0,0,0,0,0,0,12]),(12, #[0,0,0,0,0,0,0]),(8, #[0,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,15]),(13, #[0,0,0,0,0,0,0])]
theorem q15 : FanoMRV.check 4 (block ps) p15 18 0 [194,4610,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_15 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [194,4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q15
def p17 : FanoMRV.Plan := #[(14, #[2,0,6,0,0,14,0]),(8, #[0,3,0,0,4,0,0]),(13, #[0,0,0,0,0,0,0]),(9, #[0,5,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,7,0,0,10,0,13]),(13, #[8,0,0,0,0,0,0]),(3, #[0,0,0,9,0,0,0]),(15, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,11,0,0]),(6, #[0,0,0,0,0,12,0]),(4, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,0]),(8, #[0,15,0,0,16,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q17 : FanoMRV.check 4 (block ps) p17 18 0 [138,1090,4610,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_17 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [138,1090,4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q17
def p18 : FanoMRV.Plan := #[(14, #[2,0,6,0,0,8,0]),(4, #[0,0,3,0,0,0,0]),(3, #[0,0,0,0,4,5,0]),(9, #[0,0,0,0,0,0,0]),(8, #[0,0,0,0,0,0,0]),(5, #[0,0,0,0,0,0,7]),(6, #[0,0,0,0,0,0,0]),(8, #[0,9,0,0,10,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,0,0,0])]
theorem q18 : FanoMRV.check 4 (block ps) p18 18 0 [8202,1090,4610,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_18 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8202,1090,4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q18
end ShanDenseSearch.Fano2435.Rep12
