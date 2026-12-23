import F2435Rep12C3
namespace ShanDenseSearch.Fano2435.Rep12
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem s12_16 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 7 [138,266,522,1034,2058,4106,8202] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_17 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 266 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 266 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 522 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 522 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 1034 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 1034 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 2058 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 2058 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 4106 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [1090,4610,2312,1537,7,56,73,896,3200,12416,5376] 4106 = false := by decide +kernel
    simp [err] at ha
  · exact s12_18 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p19 : FanoMRV.Plan := #[(7, #[2,0,0,11,0,0,0]),(12, #[0,0,3,4,7,0,0]),(9, #[0,0,0,0,0,0,0]),(9, #[0,0,0,5,0,0,0]),(6, #[0,6,0,0,0,0,0]),(11, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,8,0,0]),(8, #[0,0,0,9,0,0,0]),(16, #[10,0,0,0,0,0,0]),(3, #[0,0,0,0,0,0,0]),(12, #[0,0,12,13,17,0,0]),(9, #[0,0,0,0,0,0,0]),(4, #[0,0,0,0,0,14,0]),(9, #[15,0,0,0,0,0,0]),(6, #[0,16,0,0,0,0,0]),(14, #[0,0,0,0,0,0,0]),(9, #[0,0,0,0,18,0,0]),(6, #[0,0,0,0,0,0,0])]
theorem q19 : FanoMRV.check 4 (block ps) p19 18 0 [8258,4610,2312,1537,7,56,73,896,3200,12416,5376] = true := by decide +kernel
theorem s12_19 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [8258,4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := FanoMRV.impossible h hits (by decide +kernel) sub q19
theorem s12_14 {H : List Nat} (h : Coherent 4 H) (hits : Hits ps H) (sub : [4610,2312,1537,7,56,73,896,3200,12416,5376] ⊆ H) : False := by
  obtain ⟨v,hv,hm⟩ := hits 10 [194,322,578,1090,2114,4162,8258] (by decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s12_15 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,2312,1537,7,56,73,896,3200,12416,5376] 322 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,2312,1537,7,56,73,896,3200,12416,5376] 322 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,2312,1537,7,56,73,896,3200,12416,5376] 578 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,2312,1537,7,56,73,896,3200,12416,5376] 578 = false := by decide +kernel
    simp [err] at ha
  · exact s12_16 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
  · have ha := h [4610,2312,1537,7,56,73,896,3200,12416,5376] 2114 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,2312,1537,7,56,73,896,3200,12416,5376] 2114 = false := by decide +kernel
    simp [err] at ha
  · have ha := h [4610,2312,1537,7,56,73,896,3200,12416,5376] 4162 (by decide +kernel) (List.cons_subset.mpr ⟨hm,sub⟩)
    have err : admissible 4 [4610,2312,1537,7,56,73,896,3200,12416,5376] 4162 = false := by decide +kernel
    simp [err] at ha
  · exact s12_19 h hits (List.cons_subset.mpr ⟨hm,sub⟩)
def p21 : FanoMRV.Plan := #[(11, #[0,0,0,2,0,0,9]),(3, #[0,0,0,3,5,7,0]),(15, #[0,0,0,0,0,0,4]),(16, #[0,0,0,0,0,0,0]),(13, #[0,0,0,0,0,0,6]),(16, #[0,0,0,0,0,0,0]),(12, #[0,0,0,0,0,0,8]),(15, #[0,0,0,0,0,0,0]),(3, #[0,0,0,0,10,13,0]),(13, #[0,0,0,11,0,0,0]),(16, #[0,0,0,0,0,0,12]),(8, #[0,0,0,0,0,0,0]),(12, #[0,0,0,14,0,0,0]),(15, #[0,0,0,0,0,0,15]),(9, #[0,0,0,0,0,0,0])]
end ShanDenseSearch.Fano2435.Rep12
